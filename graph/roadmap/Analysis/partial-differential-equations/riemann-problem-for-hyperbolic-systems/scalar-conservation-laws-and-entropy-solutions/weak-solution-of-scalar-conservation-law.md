# Integral weak solution of a scalar conservation law

Let `T > 0`, let
`F : ℝ → ℝⁿ` be a locally Lipschitz flux function and let `u₀ : ℝⁿ → ℝ` be initial data
with `u₀ ∈ L^∞(ℝⁿ)`. A function `u : ℝⁿ → ℝ → ℝ` with `u ∈ L^∞(ℝⁿ × (0, T))` is
an integral weak solution of the Cauchy problem `∂ₜu + divₓ F(u) = 0` in
`ℝⁿ × (0, T)` with `u(·, 0) = u₀` when, for every test function
`φ ∈ C_c^∞(ℝⁿ × [0, T))`,
`∫₀ᵀ ∫ (u ∂ₜφ + F(u) · ∇ₓφ) dx dt + ∫ u₀ φ(·, 0) dx = 0`.
Space-time is `E (n + 1)` with time first (`spacetimePoint`); test functions are
`IsTestFunctionOn (spacetimeTestDomain T)`, hence possibly nonzero at `t = 0`.
The `LocallyLipschitz F` and `u₀ ∈ L^∞` conditions are standing assumptions on the flux
and the data. Integrals are Lebesgue integrals, taken to be `0`
when the integrand is not integrable.

## Expansion

Statement prerequisites:

- [Test function on an open set](../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

Proof prerequisites:

- [Test function on an open set](../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 3.4.1, pp. 137–139.
- [C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016](https://doi.org/10.1007/978-3-662-49451-6), Section 4.1, pp. 77–80.
