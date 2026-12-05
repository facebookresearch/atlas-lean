# Likelihood of a rearrangement distance

For `μ ≥ 0`, the expected number `λ = rT` of
rearrangement events, `likelihood S g μ` is
`L(μ | g) = ∑_{i ≥ 0} e^{-μ} μ^i / i! · α_i(g) / n^i`, with `n = |S|` and `α_i = walkCount S i`:
the Poisson weight of `i` events (`ProbabilityTheory.poissonMeasure`) times the share of the `n^i`
words of length `i` that end at `g`.
It is a `tsum`, which is `0` for a family that is not summable, and `α_i(g) / n^i` is read with
`x / 0 = 0`.

## Sources

- S. Serdoz, A. Egri-Nagy, J. Sumner, B. R. Holland, P. D. Jarvis, M. M. Tanaka and A. R. Francis, "Maximum likelihood estimates of pairwise rearrangement distances", Journal of Theoretical Biology 423 (2017), 31–40, doi:10.1016/j.jtbi.2017.04.015; arXiv:1602.03962v3, Section 3, Eq. (2).
