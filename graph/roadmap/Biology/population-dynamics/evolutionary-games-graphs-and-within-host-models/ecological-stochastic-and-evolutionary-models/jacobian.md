# Allee–fear competition model: the matrix `J(x, y)`

For all real `a`, `b`, `c`, `p`, `q`,
`x`, `y`, with `d = 1 + q y`, `jacobian a b c p q x y` is the matrix with rows
`((1 - x) (x - p) / d - a y + x (1 + p - 2 x) / d, x (-(1 - x) (x - p) q / d² - a))` and
`(-b c y, b (1 - y - c x) - b y)`, with a quotient by zero read as `0`.

## Sources

- S. Chen, F. Chen, V. Srivastava and R. D. Parshad, International Journal of Biomathematics 17 (2024), no. 8, 2350077 (numbering as in arXiv:2303.04919 v1), the Jacobian matrix (4.1), for `a, b, c, q > 0` and `0 < p < 1`.
