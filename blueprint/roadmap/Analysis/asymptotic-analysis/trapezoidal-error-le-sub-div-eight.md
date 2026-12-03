# A trapezoid estimate by the increasing part of the derivative

Let `h : ℝ → ℝ` be
differentiable, and suppose that `h' = u - v` with `u, v : ℝ → ℝ` continuous and nondecreasing.
Then for every real `a` and every `N ∈ ℕ`,
`trapezoidal_error h N a (a + N) ≤ (u(a + N) - u(a))/8`. For `N ≥ 1` the left side is the
trapezoid rule with `N` unit steps on `[a, a + N]` minus the integral:

$$\frac{h(a) + h(a + N)}{2} + \sum_{k = 1}^{N - 1} h(a + k) - \int_a^{a + N} h;$$

for `N = 0` it is `0`.

## Sources

- recomputed (the tangent-line inequality and the Hermite–Hadamard inequality for convex functions); it is the sum estimate in the proof of Oesterlé's first example, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1) (p. 316), whose proof the exposé defers to the announced article [Oe].
