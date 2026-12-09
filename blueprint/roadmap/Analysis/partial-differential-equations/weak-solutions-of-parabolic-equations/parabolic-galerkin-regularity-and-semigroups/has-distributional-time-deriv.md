# Has Distributional Time Deriv

Distributional time derivative of a Bochner trajectory on `(0, T)`.

For `1 ≤ p` and `1 ≤ q`, `HasDistributionalTimeDeriv i0 i1 T p q u v` says that
`v` is the distributional time derivative of `t ↦ i1 (i0 (u t))` on `(0, T)`.
For every smooth scalar function `φ` on ℝ with compact support in ℝ that
vanishes outside `(0, T)`, the integral of `φ′(t) • i1 (i0 (u t))` over `(0, T)`
equals the negative of the integral of `φ(t) • v(t)` there.
