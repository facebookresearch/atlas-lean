# Riemann sums of an antitone function on a uniform mesh

Let `h > 0`, `k : ℕ`, and let
`f : ℝ → ℝ` be antitone on `[x₀, x₀ + k h]`. Then the right Riemann sum is at most the integral
and the left Riemann sum at least the integral:

$$h\sum_{i\lt k} f(x_0 + (i + 1) h) \le \int_{x_0}^{x_0 + k h} f \le h\sum_{i\lt k} f(x_0 + i h).$$

## Sources

- derived here from Mathlib's unit-step comparisons `AntitoneOn.sum_le_integral` and `AntitoneOn.integral_le_sum` by the change of variables `x = x₀ + y h`.
