# Riemann sums of a monotone function on a uniform mesh

Let `h > 0`, `k : ℕ`, and let
`f : ℝ → ℝ` be monotone on `[x₀, x₀ + k h]`. Then the left Riemann sum is at most the integral and
the right Riemann sum at least the integral:

$$h\sum_{i\lt k} f(x_0 + i h) \le \int_{x_0}^{x_0 + k h} f \le h\sum_{i\lt k} f(x_0 + (i + 1) h).$$

## Sources

- derived here from Mathlib's unit-step comparisons `MonotoneOn.sum_le_integral` and `MonotoneOn.integral_le_sum` by the change of variables `x = x₀ + y h`.
