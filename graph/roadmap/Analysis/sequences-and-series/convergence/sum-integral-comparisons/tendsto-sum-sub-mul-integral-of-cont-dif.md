# Endpoint correction of uniform Riemann sums

If `f : ℝ → ℝ` is of class `C²` on `[0, 1]`,
then as `M → ∞` through the natural numbers,

$$\sum_{i\lt M} f\Big(\frac{i + 1}{M}\Big) - M \int_0^1 f \longrightarrow \frac{f(1) - f(0)}{2}.$$

## Sources

- derived here from the error bound for the trapezoidal rule, `MathlibExt.Analysis.Numerical.Certified.abs_trapezoidal_error_le` (from Mathlib's `trapezoidal_error_le_of_c2`): the difference equals `M` times the trapezoidal error, which is `O(1/M)`, plus `(f(1) - f(0))/2`.
