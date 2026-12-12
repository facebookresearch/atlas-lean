# Mean detection time as the minimal solution of the backward equation

Let `W` be a
Brownian motion under the probability measure `P` (`IsBrownianReal`) with continuous paths,
adapted to the filtration `F`, with every increment `W t - W s`, `s ≤ t`, independent of `F s`.
Let `f` be continuously differentiable with `f t ≥ 0` for `t ≥ 0`, and let `η > 0` and `σ > 0`.
Let `k (t₀, x)` be the mean detection delay `E [detectionDelay C t₀]` of every solution `C` of
`dC = (f(t) - η C) dt + σ C dW` started at level `x ∈ (0, 1]` at time `t₀` (`IsSolutionFrom` with
`g y = σ y`); in particular `k (0, c₀)` is the mean time for the solution started at `c₀` to reach
level `1`. Then

* every classical solution `u` of the backward equation (`IsBackwardSolution f η σ u`) that is
  nonnegative on `[0, ∞) × (0, 1)` satisfies `k (t₀, x) ≤ u (t₀, x)` there;
* if such a nonnegative classical solution exists, then `k` is finite on `[0, ∞) × (0, 1]` and
  `(t, x) ↦ k (t, x)` is itself a classical solution of the backward equation.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Lemma 6, Eqs. (9) and (10), and Appendix B.1.3, Eqs. (B18)–(B20).
