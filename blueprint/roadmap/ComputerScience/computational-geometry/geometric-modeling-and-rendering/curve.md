# Curve

The Bézier curve of degree `n` with control points `c 0, ..., c n` in a real vector space,
in Bernstein form `∑_{j=0}^{n} B^n_j(t) • c j`, where `B^n_j(t) = (n choose j) t^j (1 - t)^(n - j)`
is `bernsteinPolynomial ℝ n j`. Points `c j` with `j > n` are not used; the curve is defined for
every real `t`.
