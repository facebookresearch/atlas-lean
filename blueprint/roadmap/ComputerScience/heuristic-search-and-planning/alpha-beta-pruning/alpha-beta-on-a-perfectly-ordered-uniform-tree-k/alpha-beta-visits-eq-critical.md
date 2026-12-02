# Knuth and Moore's Theorem 1, on uniform trees

**Knuth and Moore's Theorem 1, on uniform trees** (1975, §6, p. 305). Let `t` be a uniform
tree with branching factor `k` and depth `d` (Knuth and Moore's degree is `k` here and their
height is `d` here), with values in a bounded linear order, whose moves are perfectly ordered
(their hypothesis (12): the first successor of every position is optimal), and whose minimax
value for the player `p` to move lies strictly between `⊥` and `⊤` (their hypothesis that the
root value is not `±∞`). Then alpha-beta run on `t` for `p` with the full window `[⊥, ⊤]`
examines no position twice, and the positions it examines are exactly the critical positions
of `t`: the Dewey positions with at most `d` moves, each below `k`, that are `Critical`.
