# Converse of the information limit for `L`-wise samples on rings

Fix `L ≥ 2`, a
per-vertex error rate `p` with `0 < p < 1/2`, `ε > 0`, locality radii `r n` and sampling rates
`λ n ≥ 0`, and take as hyperedges the `L`-cliques `ringCliques n (r n) L` of the ring. If
eventually the expected sample size `m = λ |H|` is less than `(1 - ε) m*`, with
`m* = lwiseThreshold n L p = n log n / (L (1 - e^{-D(P₀, P₁)}))`, then for every sequence of
estimators `ψ n` the worst-case error probability `P_e(ψ n)` tends to `1`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 4.2, equations (13)–(14), and Theorem 5, converse part.
