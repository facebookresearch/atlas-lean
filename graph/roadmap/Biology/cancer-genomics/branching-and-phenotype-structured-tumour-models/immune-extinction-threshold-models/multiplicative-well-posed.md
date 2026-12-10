# Well-posedness and explicit form of the multiplicative-noise biomarker SDE

Let `W` be a
Brownian motion under the probability measure `P` (`IsBrownianReal`) with continuous paths,
adapted to the filtration `F`, with every increment `W t - W s`, `s ≤ t`, independent of `F s`.
Let `f` be continuous with `f t ≥ 0` for `t ≥ 0`, let `c₀ > 0`, and let `η` and `σ` be real.
Then the equation `dC = (f(t) - η C) dt + σ C dW`, `C 0 = c₀` (`IsSolutionFrom` with
`g y = σ y`, started at time `0`) has a solution; any two solutions agree almost surely at every
time; and every solution `C` satisfies, at every time `t`, almost surely
`C t = multPath σ η c₀ f W t` and `C t > 0`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 3, Eq. (5), and Appendix B.1.1.
