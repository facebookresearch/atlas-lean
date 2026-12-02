# Rankin's integral over the strip, for two $q$-series

Let $f = \sum_{n \ge 1} a_n q^n$ and
$g = \sum_{n \ge 1} b_n q^n$ converge absolutely on $\operatorname{Im} z > 0$, and let
$w \in \mathbb{C}$ with $\operatorname{Re} w > 0$ be such that $|f|^2 y^{\operatorname{Re} w - 1}$
and $|g|^2 y^{\operatorname{Re} w - 1}$ have finite integrals over the strip $0 < x \le 1$, $y > 0$.
Then $\sum_n a_n \overline{b_n} n^{-w}$ converges absolutely and

$$\int_0^\infty \left(\int_0^1 f(x + iy)\, \overline{g(x + iy)}\, dx\right) y^{w - 1}\, dy =
(4\pi)^{-w}\, \Gamma(w) \sum_n a_n \overline{b_n}\, n^{-w}.$$

The absolute convergence comes from $|a_n b_n| \le (|a_n|^2 + |b_n|^2)/2$ and the identity for
$|f|^2$ and $|g|^2$; the identity, from Parseval's identity at each height and the interchange of
the sum and the integral over $y$.
