# Transition matrix of the alternating donation game

For real vectors `p` (player 1)
and `q` (player 2), indexed `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD` with the player's own move
first, `alternatingMatrix p q` is the matrix `M_A` on the pairs of last moves `(a₁, a₂)`, player
1's move first, whose row `(i, j)` is
`(p_ij q_jC, p_ij (1 - q_jC), (1 - p_ij) q_jD, (1 - p_ij) (1 - q_jD))`, where `q_jk` is `q` at
own move `j` and player 1's new move `k`:

`M_A = [[p_CC q_CC, p_CC (1-q_CC), (1-p_CC) q_CD, (1-p_CC)(1-q_CD)],`
`       [p_CD q_DC, p_CD (1-q_DC), (1-p_CD) q_DD, (1-p_CD)(1-q_DD)],`
`       [p_DC q_CC, p_DC (1-q_CC), (1-p_DC) q_CD, (1-p_DC)(1-q_CD)],`
`       [p_DD q_DC, p_DD (1-q_DC), (1-p_DD) q_DD, (1-p_DD)(1-q_DD)]]`.

When every entry of `p` and of `q` lies in `[0, 1]`, `M_A` is read as the transition matrix of
the pair of last moves: player 1 cooperates with probability `p_ij` after the pair `(i, j)`, and
player 2, whose own last move was `j`, then cooperates with probability `q_jk` after player 1's
new move `k`.

## Sources

- P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13 (2022), 737, Methods, Eq. 8, and Supplementary Note 1, Eq. (5).
