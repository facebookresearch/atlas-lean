# Achievability of the information limit on grids

Fix an error rate `θ` with
`0 < θ < 1/2`, an exponent `β` with `0 < β < 1/2`, `ε > 0` and sampling rates `λ k ≥ 0`, and take
the grid `gridGraph k ((k²) ^ β)` on `n = k²` vertices. If eventually its expected sample size
`m = λ |E|` is at least `(1 + ε) m*`, with `m* = gridThreshold (k²) β θ`, then there are
estimators `ψ k` whose worst-case error probability `P_e(ψ k)` tends to `0`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Theorem 2 (2), equation (11), achievability part.
