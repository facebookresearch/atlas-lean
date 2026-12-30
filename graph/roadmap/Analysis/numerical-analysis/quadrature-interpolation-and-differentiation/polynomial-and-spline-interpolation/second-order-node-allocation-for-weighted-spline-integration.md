# Second-order knot allocation for weighted spline integration

Fix $L>0$ and strictly positive smooth real $L$-periodic functions $p,w$. We want $I(f)=\int_0^L w(x)f(x)\,dx$ from $n\ge1$ point values of a real periodic locally absolutely continuous function (absolutely continuous on every compact interval) with $\int_0^L p(x)|f'(x)|^2\,dx\le1$. There is no bound on the constant part of $f$. Let $e_n$ be the least worst-case absolute error, allowing deterministic adaptive node choices, repeated nodes and arbitrary reconstruction.

Use two increasing coordinates on the lifted circle, starting at zero:

$$dy=\frac{dx}{p(x)},\qquad q(y)=p(x)w(x),\qquad ds=q(y)^{2/3}dy,\qquad S=\int_0^L w(x)^{2/3}p(x)^{-1/3}\,dx.$$

The variable $y$ makes the energy unweighted. The variable $s$, of period $S$, determines how the knots should be spaced. Define $g(s)=q(y(s))^{1/3}$. With $p,w,L$ fixed, the optimum **squared** error has expansion

$$ e_n^2=\frac{S^3}{12n^2}-\frac{S^4}{120n^4}\int_0^S\!\left(\frac{g'(s)}{g(s)}\right)^2ds+o(n^{-4})\qquad(n\to\infty).$$

The derivative is with respect to $s$. The correction is strictly negative unless $pw$ is constant. Knots equally spaced in $s$ attain this expansion, not necessarily the exact finite-$n$ optimum. Every sequence of $n$-knot meshes attaining even the leading term has normalized counting measures converging to $ds/S$; equivalently the limiting density in physical position is $w^{2/3}p^{-1/3}/S$. For meshes optimal up to $o(n^{-4})$ in squared error, their gaps $h_i$ measured in $s$ satisfy $\sum_i(h_i-S/n)^2=o(n^{-3})$.

On any fixed nonempty mesh the optimal estimate is $I(l)$, where $l$ interpolates the sampled values linearly in $y$ on each gap, including the gap crossing zero; with a single distinct knot, $l$ is constant. The sample weights are strictly positive and sum to $\int w$. If $F$ is a primitive of $q$ on the lifted $y$-line, the exact squared error is

$$ E^2=\sum_{J}\int_J(F-\bar F_J)^2\,dy,\qquad \bar F_J=|J|^{-1}\int_J F\,dy.$$

Here $J$ ranges over one period of gaps in $y$. The primitive itself need not be periodic; each gap variance is independent of its additive constant.

## Depends on

- [Quadrature rule](../numerical-quadrature/quadrature-rule.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integration by parts on each gap.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the error bound on a fixed mesh and its extremal functions.
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): the expansion of the cost of a short gap.

## Expansion

A good expansion links:

- Integration by parts for an absolutely continuous function against a smooth one on a compact interval, and on a period for periodic functions.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for the two-sided bound on the cost of one gap.
- Convergence of Riemann sums of a continuous function on tagged meshes whose largest gap tends to zero.
- Weak convergence of finite measures on the circle, the sense in which the normalized counting measures converge.
- The worst-case error of an adaptive deterministic algorithm on a class of functions, and its least value $e_n$ over algorithms using $n$ point values.

## Related topics

- [Composite trapezoidal rule](../numerical-quadrature/trapezoidal-integral.md): the case of constant weights.

## Sources

- The main result is derived here; the definitions it uses are those of the pages linked under `## Depends on`.
