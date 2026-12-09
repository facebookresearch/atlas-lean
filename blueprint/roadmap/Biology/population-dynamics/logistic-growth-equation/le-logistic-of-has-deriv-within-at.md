# Logistic comparison principle

Let `r ≥ 0`, `K > 0` and `y₀ > 0`, and let `y y' : ℝ → ℝ`
with `y 0 = y₀`, where at every `t ≥ 0` the function `y` has derivative `y' t` within `[0, ∞)`
and `y' t ≤ r (y t) (1 - y t / K)`. Then `y t ≤ logistic r K y₀ t` for every `t ≥ 0`: `y` stays
below the solution of the logistic equation `x' = r x (1 - x / K)` with `x 0 = y₀`.

## Sources

- derived here, by comparison with the explicit solution. The source's own version is what this gives together with the convergence of the logistic solution to `K` for `r > 0`: Lemma 2.2 of S. Chen, F. Chen, V. Srivastava and R. D. Parshad, International Journal of Biomathematics 17 (2024), no. 8, 2350077 (numbering as in arXiv:2303.04919 v1), states that `x' ≤ x (a - b x)` with `a, b > 0` and `x(0) > 0` gives `lim sup x ≤ a / b`.
