# Reduction to an ODE for constant shedding

Let `σ ≠ 0` and let `k` be continuous on
`(0, 1]` with `k 1 = 0`, with continuous derivative `k₁` and continuous second derivative `k₂` on
`(0, 1)`. For the constant shedding rate `f ≡ f*`, the time-independent function
`u (t, x) = k x` is a classical solution of the backward equation (`IsBackwardSolution`) exactly
when `k₂ + p k₁ = q` on `(0, 1)`, with `p = detectionDriftP f* η σ` and
`q = detectionSourceQ σ`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 7, Eq. (11), and Appendix B.1.3, Eqs. (B21)–(B23).
