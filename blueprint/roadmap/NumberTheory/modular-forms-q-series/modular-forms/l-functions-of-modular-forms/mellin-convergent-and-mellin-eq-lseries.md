# The Mellin transform of a cusp form is its `L`-series times `(2π)^{-s} Γ(s)`

Let `f` be
a cusp form of weight `k` for a subgroup `Γ` of `GL(2, ℝ)` with `1 ∈ Γ.strictPeriods`, with
`q`-expansion coefficients `aₙ = (UpperHalfPlane.qExpansion 1 f).coeff n`, so that
`f(z) = ∑ aₙ e^{2πinz}` and `a₀ = 0`. If `Re s > 0` and `∑ |aₙ| n^{-Re s}` converges, then
`t ↦ t^{s-1} f(it)` is integrable on `(0, ∞)` (`MellinConvergent`: the integral converges
absolutely) and

$$\int_0^\infty f(it)\, t^{s-1}\, dt = (2\pi)^{-s}\, \Gamma(s) \sum_{n \ge 1} a_n n^{-s},$$

the sum being Mathlib's `LSeries` of the coefficients. Here `f(it)` is written
`f (UpperHalfPlane.ofComplex (Complex.I * t))`.

Garrett, *Dirichlet series from automorphic forms* (2018), p. 1, for `f(y) = ∑ cₙ e^{-2πny}`
"assuming convergence"; Darmon, *Rational points on modular elliptic curves* (2004), (2.11),
p. 17, for a newform of level `N`.
