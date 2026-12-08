# Feasible zero-determinant strategies of a multiplayer social dilemma

If `n ≥ 2` and the
stage payoffs `a j` of a cooperator and `b j` of a defector with `j` cooperating co-players form
a social dilemma (`IsSocialDilemma`), then some memory-one strategy `p` and some `φ` make `p` a
zero-determinant strategy with baseline `l`, slope `s` and convergence factor `φ`
(`IsZeroDeterminant`) if and only if `s = 1`, or `s < 1` and, for every `j < n`,
`b_j - j/(n - 1) (b_j - a_{j-1}) / (1 - s) ≤ l` and
`l ≤ a_j + (n - j - 1)/(n - 1) (b_{j+1} - a_j) / (1 - s)`. Here `j - 1` is truncated
subtraction, which matters only for `j = 0`, where the coefficient `j/(n - 1)` is `0`, and the
value `b_n` taken for `j = n - 1` also has coefficient `0`.

## Sources

- C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014), 16425–16430, "Zero-Determinant Strategies in Multiplayer Social Dilemmas", Eq. 6 and the sentence that introduces it.
