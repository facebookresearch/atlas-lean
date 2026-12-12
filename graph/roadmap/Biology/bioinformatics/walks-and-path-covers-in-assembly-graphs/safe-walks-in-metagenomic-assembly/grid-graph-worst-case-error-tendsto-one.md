# Converse of the information limit on grids

Fix an error rate `θ` with `0 < θ < 1/2`, an
exponent `β` with `0 < β < 1/2`, `ε > 0` and sampling rates `λ k ≥ 0`, and take the grid
`gridGraph k ((k²) ^ β)` on `n = k²` vertices. If eventually its expected sample size
`m = λ |E|` is less than `(1 - ε) m*`, with
`m* = gridThreshold (k²) β θ = max (1/2) (4 β) · n log n / (1 - e^{-KL(1/2 ‖ θ)})`, then for every
sequence of estimators `ψ k` the worst-case error probability `P_e(ψ k)` tends to `1`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Theorem 2 (2), equation (11), converse part.
