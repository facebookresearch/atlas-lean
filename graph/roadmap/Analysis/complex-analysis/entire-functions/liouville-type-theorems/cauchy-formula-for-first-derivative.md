# Cauchy's integral formula for the first derivative

Fix $p\in\mathbb C$ and a real radius $r>0$. Let $U\subseteq\mathbb C$ contain the closed disk $\{w\in\mathbb C:|w-p|\le r\}$, and assume that every point of $U$ is the center of an open disk of positive radius contained in $U$. Suppose $f:U\to\mathbb C$ is holomorphic: for each $w\in U$, the limit $f'(w)=\lim_{h\to 0}(f(w+h)-f(w))/h$ exists as $h$ ranges over nonzero complex increments with $w+h\in U$.

Parametrize the boundary once counterclockwise by $\gamma(t)=p+re^{it}$ for $0\le t\le 2\pi$. For every $z$ with $|z-p|<r$,

$$
f'(z)=\frac{1}{2\pi i}\int_\gamma\frac{f(\zeta)}{(\zeta-z)^2}\,d\zeta.
$$

For a continuous function $g$ on the circle, the contour integral $\int_\gamma g(\zeta)\,d\zeta$ means $\int_0^{2\pi}g(\gamma(t))\gamma'(t)\,dt$.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Cauchy's integral formula for a circle](../../cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-integral-formula-for-a-circle.md)
- [First derivative of a Cauchy-type integral](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md)

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, textbook, version 1.10 (November 5, 2026), https://www.jirka.org/ca/ca.pdf, §3.3.2, Theorem 3.3.4, pp. 74–75 (first-order case); §3.1.2, Definition 3.1.3 and Example 3.1.4 (contour integral and circle orientation).
