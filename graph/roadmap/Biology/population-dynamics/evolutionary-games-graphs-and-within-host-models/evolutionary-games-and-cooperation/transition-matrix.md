# Transition matrix of the two-state stochastic game with memory-one strategies

Outcomes
`ω = (s_i, a, ã)` of a round, with state `s_i` (`i ∈ {1, 2}`) and actions `a` of player 1 and `ã`
of player 2 (`a, ã ∈ {C, D}`), are indexed by `Fin 8` as `4 (i - 1) + 2 a + ã` with `C = 0` and
`D = 1`. For real vectors `q = (q¹_CC, q¹_CD, q¹_DD; q²_CC, q²_CD, q²_DD)` on `Fin 6` (indexed
`0, …, 5` in this order), with the convention `q^i_DC = q^i_CD`, and `p`, `p'` on `Fin 8`, with
`p^i_{aã}` at `4 (i - 1) + 2 a + ã` and `p'^i_{ãa}` at `4 (i - 1) + 2 ã + a` (each player's own
action first), the entry of `transitionMatrix q p p'` from `ω = (s_i, a, ã)` to
`ω' = (s_{i'}, a', ã')` (`i, i' ∈ {1, 2}`, `a, ã, a', ã' ∈ {C, D}`) is `x · y · ỹ`, where `x` is
`q^i_{aã}` if `i' = 1` and `1 - q^i_{aã}` if `i' = 2`, `y` is `p^{i'}_{aã}` if `a' = C` and
`1 - p^{i'}_{aã}` if `a' = D`, and `ỹ` is `p'^{i'}_{ãa}` if `ã' = C` and `1 - p'^{i'}_{ãa}` if
`ã' = D`.

## Sources

- M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications 14 (2023), 4153, Methods, Equations 6–9.
