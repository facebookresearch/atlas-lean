# Cooperation-rate formula of the two-state stochastic game

For a real vector `v` on the
eight outcomes, indexed as in `transitionMatrix` (`v^i_{aã}` at `4 (i - 1) + 2 a + ã` for
`i ∈ {1, 2}` and `a, ã ∈ {C, D}`, with `C = 0` and `D = 1`),
`cooperationRate v = ∑_{i = 1}^{2} (v^i_CC + (v^i_CD + v^i_DC) / 2)`, that is
`v 0 + (v 1 + v 2) / 2 + (v 4 + (v 5 + v 6) / 2)`.

## Sources

- M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications 14 (2023), 4153, Methods, Equation 11.
