# Payoff formula of the two-state stochastic game

For real numbers `b₁`, `b₂`, `c` and a
real vector `v` on the eight outcomes, indexed as in `transitionMatrix` (`v^i_{aã}` at
`4 (i - 1) + 2 a + ã` for `i ∈ {1, 2}` and `a, ã ∈ {C, D}`, with `C = 0` and `D = 1`),
`payoff b₁ b₂ c v = b₁ (v¹_CC + v¹_DC) + b₂ (v²_CC + v²_DC) - c (v¹_CC + v¹_CD + v²_CC + v²_CD)`,
that is `b₁ (v 0 + v 2) + b₂ (v 4 + v 6) - c (v 0 + v 1 + v 4 + v 5)`.

## Sources

- M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications 14 (2023), 4153, Methods, Equation 10.
