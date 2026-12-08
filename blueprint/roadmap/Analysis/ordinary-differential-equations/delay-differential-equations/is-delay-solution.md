# Solution of a delay differential equation with discrete delays

For a right-hand side
`f : ℝ → E → (ι → E) → E`, delays `τ : ι → ℝ`, a history length `r` and a history `φ : ℝ → E`,
`IsDelaySolution f τ r φ y` says that `y : ℝ → E` solves `y'(t) = f(t, y(t), (y(t - τ j))_j)` with
history `φ`: `y = φ` on `[-r, 0]`, `y` is continuous on `[-r, ∞)`, and at every `t ≥ 0` the right
derivative of `y` is `f(t, y(t), (y(t - τ j))_j)`. The intended setting is `0 ≤ τ j ≤ r` for every
`j`; the values of `y` before `-r` are not constrained.

## Sources

- the standard notion of solution of a delay differential equation with a given history, as in Y. Kuang, *Delay Differential Equations with Applications in Population Dynamics*, Mathematics in Science and Engineering 191, Academic Press (1993), Chapter 2; J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.A, Proposition 1, use it for a system with two discrete delays and cite this book for its theory.
