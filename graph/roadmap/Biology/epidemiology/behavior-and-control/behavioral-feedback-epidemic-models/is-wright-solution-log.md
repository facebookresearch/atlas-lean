# Wright's equation beyond the restriction threshold

Let `R₀ > 0`, `σ > 0`, `λ_C > 0` and
`d ≥ 0`, let `Ĩ` solve the delayed feedback equation, and let `σ Ĩ(s) ≥ λ_C` (so `Ĩ(s) > 0` and the
restriction is `σ Ĩ(s) / λ_C`) for every `s ≥ -d`. Then `y = log (Ĩ⋆ / Ĩ)` solves Wright's
equation `y'(t) = -γ (e^{y(t - d)} - 1)` in the sense of
`MathlibExt.Biology.Dynamics.DelayedLogistic.IsWrightSolution`.

## Sources

- F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, proof of Theorem 1, Eq. (8).
