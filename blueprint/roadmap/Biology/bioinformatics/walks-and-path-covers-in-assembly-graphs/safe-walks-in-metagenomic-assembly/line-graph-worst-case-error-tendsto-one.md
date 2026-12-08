# Converse of the information limit on lines

Fix an error rate `θ` with `0 < θ < 1/2`, an
exponent `β` with `0 < β < 1`, `ε > 0` and sampling rates `λ n ≥ 0`, and take the line
`lineGraph n ⌊n ^ β⌋`. If eventually its expected sample size `m = λ |E|` is less than
`(1 - ε) m*`, with `m* = lineThreshold n β θ = max (1/2) β · n log n / (1 - e^{-KL(1/2 ‖ θ)})`,
then for every sequence of estimators `ψ n` the worst-case error probability `P_e(ψ n)` tends
to `1`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Theorem 2 (1), equation (10), converse part.
