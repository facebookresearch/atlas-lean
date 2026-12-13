# Solution of a biomarker SDE from a starting time

On a measure space `(Ω, P)` with a
filtration `F` and a driving process `W`, the process `C` solves
`dC = (f(t) - η C) dt + g(C) dW` from level `x` at time `t₀` if `C` is `F`-progressive, almost
surely has continuous paths, `s ↦ g (C s)` is Itô-approximable on every `[0, t]`
(`ProbabilityTheory.IsItoApproximable`), almost surely `C t = x` for every `t ≤ t₀`, and for
every `t ≥ t₀`, almost surely,
`C t = x + ∫_{t₀}^t (f(u) - η C u) du + (∫_0^t g(C) dW - ∫_0^{t₀} g(C) dW)`,
with the `L²` Itô integral `ProbabilityTheory.itoIntegral`. Multiplicative noise is
`g y = σ y` and square-root noise is `g y = σ √y`, with `Real.sqrt`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Eqs. (2) and (3), and Appendix B, Eqs. (B14)–(B16) and (B29).
