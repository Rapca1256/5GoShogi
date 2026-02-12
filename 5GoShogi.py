from collections import Counter, deque
import copy

# 盤面の大きさ
STATE_SIZE = 5

# 駒番号をこれで割ってGoGoShogi.directionsに代入
PIECE_TYPE_MOD = 11

# 成れる範囲の大きさ（0行目、4行目）
PROMOTE_LINE = 1

# 千日手
REP_LIMIT = 4

# 駒定数
PAWN = 1
SILVER = 2
GOLD = 3
BISHOP = 4
ROOK = 5
KING = 6
PPAWN = 7
PSILVER = 8
PBISHOP = 9
PROOK = 10

# 駒の和名
CONVERT_TO_NAME = {
    0: '　',
    1: '歩',
    2: '銀',
    3: '金',
    4: '角',
    5: '飛',
    6: '王',
    7: 'と',
    8: '成',
    9: '馬',
    10: '龍'
}

# なれる駒の対応表
PROMOTE = {
    1: 7,
    2: 8,
    3: -1,
    4: 9,
    5: 10,
    6: -1,
    7: -1,
    8: -1,
    9: -1,
    10: -1
}
# 取るときに昇格状態を解除
DEPROMOTE = {
    1: 1,
    2: 2,
    3: 3,
    4: 4,
    5: 5,
    6: 6,
    7: 1,
    8: 2,
    9: 4,
    10: 5
}

MUST_PROMOTE = [PAWN] # 端まで行ったときに成る必要がある

class GoGoShogi:
    def __init__(self):
        self.direction = {
            1: [(1, 0, 1)], # 歩: 前1
            2: [(1, 0, 1), (1, 1, 1), (1, -1, 1), (-1, 1, 1), (-1, -1, 1)], # 銀: 前, 前右, 前左, 後右, 後左
            3: [(1, 0, 1), (1, -1, 1), (1, 1, 1), (0, 1, 1), (0, -1, 1), (-1, 0, 1)], # 金: 前, 前左, 前右, 右, 左, 後
            4: [(1, 1, 5), (-1, 1, 5), (1, -1, 5), (-1, -1, 5)], # 角: 斜め
            5: [(0, 1, 5), (1, 0, 5), (0, -1, 5), (-1, 0, 5)], # 飛車: 縦横
            6: [(1, -1, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1), (-1, 1, 1), (-1, 0, 1), (-1, -1, 1), (0, -1, 1)], # 王: 全方位
            7: [(1, 0, 1), (1, -1, 1), (1, 1, 1), (0, 1, 1), (0, -1, 1), (-1, 0, 1)], # と金 (金と同じ)
            8: [(1, 0, 1), (1, -1, 1), (1, 1, 1), (0, 1, 1), (0, -1, 1), (-1, 0, 1)], # 成銀 (金と同じ)
            9: [(1, 1, 5), (-1, 1, 5), (1, -1, 5), (-1, -1, 5), (1, 0, 1), (0, 1, 1), (-1, 0, 1), (0, -1, 1)], # 馬 (角+十字1)
            10: [(0, 1, 5), (1, 0, 5), (0, -1, 5), (-1, 0, 5), (1, 1, 1), (-1, 1, 1), (-1, -1, 1), (1, -1, 1)] # 龍 (飛車+斜め1)
        }
        self.reset() # 初期化時にresetを呼ぶ

    def reset(self):
        self.state = [[16, 15, 13, 14, 17],
                      [0, 0, 0, 0, 12],
                      [0, 0, 0, 0, 0],
                      [1, 0, 0, 0, 0],
                      [6, 3, 2, 4, 5]]

        self.turn = 1 # 先手番(1)で初期化

        # Counterの初期化構文を修正
        self.captured = {1: Counter({i:0 for i in range(1, 11)}), -1: Counter({i: 0 for i in range(1, 11)})}

        self.history = Counter() # 過去の盤面ハッシュの出現回数
        self.history_queue = deque() # 時系列順の記録
        self.record() # 初期盤面を記録

    def _piece_type(self, y, x):
        """駒の所有者、種類を取得"""
        if self.state[y][x] == 0:
            return 0, 0

        owner = -1 if self.state[y][x] > PIECE_TYPE_MOD else 1
        p_type = self.state[y][x] % PIECE_TYPE_MOD

        return owner, p_type

    def _get_can_go(self, y, x):
        """指定されたマスから移動できるマスを取得"""
        if not (0 <= y < STATE_SIZE and
                0 <= x < STATE_SIZE and
                self.state[y][x] > 0):
            return [] # Falseではなく空リストを返す方が安全

        whose, p_type = self._piece_type(y, x)

        legals = []

        transfars = self.direction[p_type]
        for transfar in transfars:
            done = False
            for d in range(1, transfar[2] + 1):
                # 移動方向を必要に応じて移動を反転
                pos = (y - transfar[0] * d * whose, x + transfar[1] * d * whose)

                if not (0 <= pos[0] < STATE_SIZE and
                        0 <= pos[1] < STATE_SIZE):
                    break

                whose_to, p_type_to = self._piece_type(*pos)

                # 相手の駒ならここまで探索
                if whose * whose_to == -1:
                    done = True
                # 自分の駒なら即時探索終了
                elif whose_to == whose: # p_type_to != 0 だと相手の駒でもbreakしてしまうため修正
                    break

                legals.append(pos)

                if done:
                    break

        return legals

    def _can_move(self, y1, x1, y2, x2):
        """王手などを無視して移動可能か判定"""

        # 範囲内か確認
        if not (0 <= y1 < STATE_SIZE and
                0 <= x1 < STATE_SIZE and
                0 <= y2 < STATE_SIZE and
                0 <= x2 < STATE_SIZE and
                self.state[y1][x1] > 0):
            return False

        whose, _ = self._piece_type(y1, x1)

        if whose != self.turn:
            return False

        for legal in self._get_can_go(y1, x1):
            if legal == (y2, x2):
                return True

        return False

    def is_legal_move(self, y1, x1, y2, x2, promote=False):
        """(y1, x1)から(y2, x2)への遷移が有効か判定"""
        if not self._can_move(y1, x1, y2, x2):
            return False

        # 成り判定：成る指定があるのに成れない、または強制的に成る必要がある場合のチェックなどは簡易的に省略可能だが、
        # ここでは成れる場所かどうかのチェックを入れる
        if promote and not self._can_promote(y1, x1, y2, x2):
            return False

        # 歩が端まで行って成っていないと動けないから除外
        if (self.state[y1][x1] % PIECE_TYPE_MOD in MUST_PROMOTE and
            (self.turn == 1 and y1 == 0) or
             (self.turn == -1 and y1 == STATE_SIZE - PROMOTE_LINE) and
            promote == False):
             return False

        # 実際に動かしてみる
        # move内でis_legal_moveを呼ばないようにするため、フラグなどを渡すか、moveはチェックしない仕様にする
        # ここでは「一時的に動かして、戻す」処理を手動で行うか、move/undoを使う

        # 現在のハッシュを保持（undoで戻りすぎない確認用だが、undoの実装次第）
        # self.move は turn を変えてしまうので、チェック用に呼ぶなら注意が必要

        self.move(y1, x1, y2, x2, promote) # ここで move が is_legal_move を呼ばないように修正済み

        king_position = self._where_king()

        # moveしたことでturnが入れ替わっている。
        # 「自分の王」は king_position[-self.turn] になる（turnは相手になっているため）
        my_king_pos = king_position[-self.turn]

        is_suicide = False
        if my_king_pos is None:
             # 王様がいない（デバッグ中など）
             is_suicide = True
        else:
            # 相手（現在のself.turn）の全駒が、自分の王（my_king_pos）に移動できるか確認
            for y in range(STATE_SIZE):
                for x in range(STATE_SIZE):
                    if self._can_move(y, x, *my_king_pos):
                        is_suicide = True
                        break
                if is_suicide:
                    break

        # 千日手チェック
        snapshot = self._encode_hist()
        is_repetition = self.history[snapshot] >= REP_LIMIT

        if is_suicide or is_repetition:
            self.undo()
            return False

        self.undo()
        return True

    def move(self, y1, x1, y2, x2, promote=False):
        """
        駒を実際に動かす。
        注意: このメソッド内では is_legal_move のチェックを行わない（無限ループ防止）。
        外部で is_legal_move を呼んでから実行することを想定する。
        """

        _, p_type_to = self._piece_type(y2, x2)
        if p_type_to != 0:
            # 取った駒は成りを解除して持ち駒へ
            raw_piece = DEPROMOTE[p_type_to]
            self.captured[self.turn][raw_piece] += 1

        if promote:
            # 元のマスを0にし、先のマスを成った駒にする
            p_type_from = self.state[y1][x1] % PIECE_TYPE_MOD
            # stateの設定には所有者情報が必要だが、移動するのは手番プレイヤーなのでself.turnで判定可能
            # ただし、元々の値を保持した方が安全
            owner = 1 if self.state[y1][x1] <= PIECE_TYPE_MOD else -1
            promoted_type = PROMOTE[p_type_from]

            self.state[y1][x1] = 0
            # 所有者が-1なら +11 する
            base_val = promoted_type + (PIECE_TYPE_MOD if owner == -1 else 0)
            self.state[y2][x2] = base_val
        else:
            # そのまま移動
            self.state[y2][x2] = self.state[y1][x1]
            self.state[y1][x1] = 0

        self.turn *= -1
        self.record()
        return True

    def record(self):
        """現在の盤面を記録する"""
        snapshot = self._encode_hist()
        self.history[snapshot] += 1
        self.history_queue.append(snapshot)

    def undo(self):
        """最新の行動を取り消す"""
        if not self.history_queue:
            return

        latest = self.history_queue.pop()
        # historyカウントを減らす
        self.history[latest] = max(self.history[latest] - 1, 0)

        # 一つ前の状態に戻すには、popした後の末尾を見る必要があるが、
        # この実装では history_queue に「変更後の状態」が入っているため、
        # undoするには「変更前の状態」を知る必要がある。
        # 現在の実装だと `_decode_hist` で状態を上書きしているので、
        # recordが「行動後」の状態を保存しているなら、undoは「行動前（一つ前のrecord）」に戻す必要がある。

        # 簡易的な修正: history_queueからpopしたものを捨てるだけでは戻らない。
        # 直前の状態を知るために、history_queueの末尾（pop後）を取得してデコードする

        if not self.history_queue:
            # 初期状態に戻った場合など
            # ここではreset相当の状態が必要だが、簡略化のため何もしないか、初期盤面再設定が必要
            # 今回のコード構造だと、_encode_histの内容でstateを完全復元できるので、
            # 「今の状態」をpopして捨てて、「一つ前の状態」をpeekして復元するのが正しいundo
            pass
        else:
            prev_snapshot = self.history_queue[-1]
            self.state, self.captured, self.turn = self._decode_hist(prev_snapshot)

    def _encode_hist(self):
        """現在の状態をエンコードしてhistoryに追加できるようにする"""
        tuple_state = tuple(tuple(r) for r in self.state)
        # 辞書のままだとハッシュ化できないため、タプル化
        # captured = {1: Counter, -1: Counter}
        # 順序を固定するためにsortedを使う
        cap1 = tuple(sorted(self.captured[1].items()))
        cap2 = tuple(sorted(self.captured[-1].items()))
        snapshot = (tuple_state, (cap1, cap2), self.turn)
        return snapshot

    def _decode_hist(self, hist):
        t_state, t_captured, turn = hist
        state = [list(r) for r in t_state]
        captured = {1: Counter(), -1: Counter()}
        for item in t_captured[0]:
            captured[1][item[0]] = item[1]
        for item in t_captured[1]:
            captured[-1][item[0]] = item[1]
        return (state, captured, turn)

    def _where_king(self):
        kings = {1: None, -1: None}
        for y in range(STATE_SIZE):
            for x in range(STATE_SIZE):
                who, p_type = self._piece_type(y, x)
                if p_type == KING:
                    kings[who] = (y, x)
        return kings

    def _is_legal_put(self, y, x, p_type):
        # 所有者は手番プレイヤー
        owner = self.turn

        if self.captured[owner][p_type] == 0 or self.state[y][x] != 0:
            return False

        # 一時的に配置
        original_val = self.state[y][x]
        put_val = p_type + (PIECE_TYPE_MOD if owner == -1 else 0)
        self.state[y][x] = put_val

        # 打ち歩詰め等のチェックはここで行うが、
        # まずは「動ける場所があるか（行き所のない駒）」チェック
        # メソッド名修正: _get_legal_go -> _get_can_go
        if not self._get_can_go(y, x):
            self.state[y][x] = original_val
            return False

        self.state[y][x] = original_val

        if p_type != 1: # 歩以外ならOK
            return True

        # 二歩か判定
        for i in range(STATE_SIZE):
            o, p = self._piece_type(i, x)
            if p == 1 and o == owner:
                return False

        # 打ち歩詰め判定は省略（必要に応じて実装）

        return True


    def put(self, y, x, p_type):
        if not self._is_legal_put(y, x, p_type):
            return

        owner = self.turn
        put_val = p_type + (PIECE_TYPE_MOD if owner == -1 else 0)
        self.state[y][x] = put_val
        self.captured[self.turn][p_type] -= 1

        self.turn *= -1
        self.record()

    def get_legal_action(self):
        """現在可能な行動をすべて列挙する"""
        legals = {'put': [], 'move': []}
        for y in range(STATE_SIZE):
            for x in range(STATE_SIZE):
                # 持ち駒を打つ（空きマスに対して）
                if self.state[y][x] == 0:
                    for p, c in self.captured[self.turn].items():
                        if c > 0:
                            if self._is_legal_put(y, x, p):
                                legals['put'].append((y, x, p))
                else:
                    # 盤上の駒を動かす（自分の駒に対して）
                    whose, _ = self._piece_type(y, x)
                    if whose == self.turn:
                        for legal in self._get_can_go(y, x):
                            # 移動先
                            ny, nx = legal
                            # 成れる場合
                            if self._can_promote(y, x, ny, nx):
                                # 本当に合法手か（王手放置など）チェック
                                if self.is_legal_move(y, x, ny, nx, True):
                                    legals['move'].append((y, x, ny, nx, True))

                            # 成らない場合（不成）
                            if self.is_legal_move(y, x, ny, nx, False):
                                legals['move'].append((y, x, ny, nx, False))
        return legals

    def _can_promote(self, y1, x1, y2, x2):
        owner, p_type = self._piece_type(y1, x1)

        if owner == 0 or PROMOTE[p_type] == -1:
            return False

        # 修正: STATE -> STATE_SIZE
        if owner == 1 and (y2 <= PROMOTE_LINE - 1 or y1 <= PROMOTE_LINE - 1): # 移動先または移動元が敵陣
            return True
        elif owner == -1 and (y2 >= STATE_SIZE - 1 - PROMOTE_LINE or y1 >= STATE_SIZE - 1 - PROMOTE_LINE):
            return True

        return False

    def __str__(self):
        """現在の盤面をわかりやすく文字列化する"""
        s = 'ーーーーーーーーーーーーーーーー\n'
        for l in self.state:
            for m in l:
                turn = '後' if m > 10 else ('先' if m > 0 else '　')
                s += '｜' + turn + CONVERT_TO_NAME[m % PIECE_TYPE_MOD]
            s += '｜\nーーーーーーーーーーーーーーーー\n'
        turn_jp = '後' if self.turn == -1 else '先'
        s += f'番: {turn_jp}手 持ち駒: {self.captured}'

        return s

    def _is_king_attacked(self, color):
        """指定した色の王が現在王手されているか判定するヘルパー関数"""
        kings = self._where_king()
        king_pos = kings[color]

        # 王がいない（取られている）場合は便宜上王手状態とする
        if king_pos is None:
            return True

        opponent = -1 * color

        # 既存の_can_moveはself.turnに依存するため、一時的に手番を偽装してチェックする
        # （_can_moveを書き換えるより安全なため）
        original_turn = self.turn
        self.turn = opponent

        is_attacked = False
        for y in range(STATE_SIZE):
            for x in range(STATE_SIZE):
                # 相手の駒が王の位置に移動できるか
                if self._can_move(y, x, *king_pos):
                    is_attacked = True
                    break
            if is_attacked:
                break

        # 手番を戻す
        self.turn = original_turn
        return is_attacked

    def is_stalemate(self):
        """
        現在の手番プレイヤーに合法手があるか判定する。
        True: 合法手がない（負け確定）
        False: 合法手がある
        """
        legals = self.get_legal_action()
        # 'put' も 'move' も空なら合法手なし
        if not legals['put'] and not legals['move']:
            return True
        return False

    def is_checkmate(self):
        """
        現在の手番プレイヤーが「詰み（王手がかかっていて、かつ逃げ場がない）」か判定する。
        """
        # まず合法手がないか確認
        if not self.is_stalemate():
            return False

        # 合法手がなく、かつ現在王手がかかっているならチェックメイト
        if self._is_king_attacked(self.turn):
            return True

        return False

    def is_win(self, color):
        """
        指定したプレイヤー(color)が勝利しているか判定する。
        勝利条件: 相手の手番で、相手に合法手がない場合。
        """
        # 自分の手番で勝利することは（ルール上）ない（相手の手番で詰みが確定するため）
        if self.turn == color:
            return False

        # 相手の手番で、相手がStalemate（合法手なし）なら、こちらの勝ち
        # 注: 5五将棋では王手放置などの反則負けはis_legal_moveで弾かれる前提
        if self.is_stalemate():
            return True

        return False

    def check_game_end(self):
        """
        ゲームの終了状態を判定する。

        Returns:
            is_end (bool): ゲームが終了したかどうか
            winner (int): 勝者 (1: 先手, -1: 後手, 0: 引き分け, None: 継続中)
            reason (str): 終了理由 ("詰み", "手詰まり", "千日手", "王の捕獲", None)
        """
        # 1. 王の存在チェック（念のため：王を取られたら負け）
        kings = self._where_king()
        if kings[self.turn] is None:
            return True, -self.turn, "王の捕獲" # 自分の王がいない＝相手の勝ち

        # 2. 千日手（Sennichite）の判定
        # ※ self.history が実装されている前提です。なければこのブロックは省略可
        # 現在の盤面のハッシュ値が過去に4回以上出現していたら千日手
        # (通常は引き分け、または連続王手の千日手は反則負けなどのルールがある)
        current_hash = str(self) # 簡易的なハッシュとして文字列表現を使用
        # もし self.history (過去の局面リスト) を持っているなら：
        snapshot = self._encode_hist()
        is_repetition = self.history[snapshot] >= REP_LIMIT
        if is_repetition:
             return True, 0, "千日手" # 0は引き分け

        # 3. 合法手の有無チェック
        legals = self.get_legal_action()
        has_legal_moves = (len(legals['move']) > 0) or (len(legals['put']) > 0)

        # 合法手がある場合、ゲームは続行
        if has_legal_moves:
            return False, None, None

        # --- 合法手がない場合（ゲーム終了） ---

        # 4. 詰み（Checkmate）か、手詰まり（Stalemate）かの判定
        if self._is_king_attacked(self.turn):
            # 王手がかかっていて、かつ合法手がない ＝ 詰み
            return True, -self.turn, "詰み"
        else:
            # 王手はかかっていないが、動かせる駒がない ＝ 手詰まり
            # ※将棋では「動ける手がない」場合は負けになります
            return True, -self.turn, "手詰まり"


class AlphaBeta:
    """Alpha-Beta探索で手を選ぶCPU。"""

    PIECE_SCORE = {
        PAWN: 1,
        SILVER: 3,
        GOLD: 4,
        BISHOP: 5,
        ROOK: 6,
        KING: 100,
        PPAWN: 4,
        PSILVER: 5,
        PBISHOP: 7,
        PROOK: 8
    }

    def __init__(self, max_depth=2):
        self.max_depth = max_depth

    def choose_action(self, shogi):
        """現在手番の最善手を返す。戻り値: ("move"|"put", action_tuple)"""
        legals = shogi.get_legal_action()
        actions = self._combine_actions(legals)
        if not actions:
            return None

        root_color = shogi.turn
        best_score = -float('inf')
        best_action = actions[0]
        alpha = -float('inf')
        beta = float('inf')

        for action in actions:
            child = copy.deepcopy(shogi)
            self._apply_action(child, action)
            score = self._search(child, self.max_depth - 1, alpha, beta, root_color)
            if score > best_score:
                best_score = score
                best_action = action
            alpha = max(alpha, best_score)

        return best_action

    def _search(self, shogi, depth, alpha, beta, root_color):
        is_end, winner, _ = shogi.check_game_end()
        if is_end:
            if winner == 0:
                return 0
            return 10000 if winner == root_color else -10000

        if depth == 0:
            return self._evaluate(shogi, root_color)

        legals = shogi.get_legal_action()
        actions = self._combine_actions(legals)
        if not actions:
            return self._evaluate(shogi, root_color)

        maximizing = (shogi.turn == root_color)

        if maximizing:
            value = -float('inf')
            for action in actions:
                child = copy.deepcopy(shogi)
                self._apply_action(child, action)
                value = max(value, self._search(child, depth - 1, alpha, beta, root_color))
                alpha = max(alpha, value)
                if alpha >= beta:
                    break
            return value

        value = float('inf')
        for action in actions:
            child = copy.deepcopy(shogi)
            self._apply_action(child, action)
            value = min(value, self._search(child, depth - 1, alpha, beta, root_color))
            beta = min(beta, value)
            if alpha >= beta:
                break
        return value

    def _evaluate(self, shogi, root_color):
        """root_color視点の評価値（大きいほど有利）。"""
        score = 0

        for y in range(STATE_SIZE):
            for x in range(STATE_SIZE):
                owner, p_type = shogi._piece_type(y, x)
                if owner == 0:
                    continue
                value = self.PIECE_SCORE[p_type]
                score += value if owner == root_color else -value

        for p_type, count in shogi.captured[root_color].items():
            score += self.PIECE_SCORE[p_type] * count
        for p_type, count in shogi.captured[-root_color].items():
            score -= self.PIECE_SCORE[p_type] * count

        return score

    @staticmethod
    def _combine_actions(legals):
        actions = [('move', action) for action in legals['move']]
        actions.extend(('put', action) for action in legals['put'])
        return actions

    @staticmethod
    def _apply_action(shogi, action):
        action_type, params = action
        if action_type == 'move':
            shogi.move(*params)
        else:
            shogi.put(*params)


if __name__ == '__main__':
    shogi = GoGoShogi()
    cpu = AlphaBeta(max_depth=2)

    while True:
        print(str(shogi))
        is_end, winner, reason = shogi.check_game_end()

        if is_end:
            winner_name = "先手" if winner == 1 else ("後手" if winner == -1 else "引き分け")
            print(f"ゲーム終了: {winner_name} ({reason})")
            break

        selected = cpu.choose_action(shogi)
        if selected is None:
            print("合法手がありません")
            break

        action_type, action = selected
        print(f"選択: {action_type}, {action}")

        if action_type == 'move':
            shogi.move(*action)
        else:
            shogi.put(*action)

