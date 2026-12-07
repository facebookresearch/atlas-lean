# Allee–fear competition model: forward solutions

For all real `a`, `b`, `c`, `p`, `q` and
`x y : ℝ → ℝ`, `IsForwardSolution a b c p q x y` says that at every `t ≥ 0` the function `x` has
derivative `xDot a p q (x t) (y t)` and `y` has derivative `yDot b c (x t) (y t)`, both within
`[0, ∞)` (one-sided at `t = 0`).

## Sources

- S. Chen, F. Chen, V. Srivastava and R. D. Parshad, International Journal of Biomathematics 17 (2024), no. 8, 2350077 (numbering as in arXiv:2303.04919 v1), system (2.2) with the initial condition (2.3), `x(0) > 0` and `y(0) > 0`, for `a, b, c, q > 0` and `0 < p < 1`.
