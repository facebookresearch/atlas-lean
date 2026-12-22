# The entropy is 1-strongly convex on the closed simplex, in convex-combination form

On
the probability simplex $\Delta_n$, boundary included, viewed in $\mathbb{R}^n$ with the $\ell_1$
norm $\lVert x \rVert_1 = \sum_i |x_i|$, the entropy $H(x) = \sum_i x_i \log x_i$ (with
$0 \log 0 = 0$) is 1-strongly convex: for all $x, y \in \Delta_n$ and $a, b \ge 0$ with
$a + b = 1$, $H(a x + b y) \le a H(x) + b H(y) - \frac{a b}{2} \lVert x - y \rVert_1^2$.

## Sources

- S. Shalev-Shwartz, *Online Learning and Online Convex Optimization*, Foundations and Trends in Machine Learning 4 (2012), Example 2.5, which states it over the positive vectors summing to $1$; the boundary points are derived here.
