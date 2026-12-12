# Solution of the constrained adaptive dynamics of the team game

`α : ℝ → L^p[0, 1]` solves
`∂ₜ f = A f`, `f(0) = f₀`, on `[0, ∞)`: it is continuous on `[0, ∞)`, `α 0 = f₀`, and at every
`t ≥ 0` it has the right derivative `A (α t)`.

## Sources

- introduced here, for the solutions of the initial value problem of C.-J. Karlsson, P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version read), §3.3, Eq. (23), which is stated there with the derivative `d/dt α(t) = A(α(t))` for curves `α : [0, ∞) → L^p[0, 1]`; the solution built there (Lemma 3.7, Theorem 3.8) is a piecewise `C¹` curve, with a one-sided derivative at the switching time.
