# Holomorphic parameter integrals with a local integrable majorant

Let $U$ be a domain in $\mathbb C$, $(Y,\mathcal A,\mu)$ a measure space and $A\in\mathcal A$. Suppose $f:U\times Y\to\mathbb C$ is measurable in $y$ for each fixed $z$, and holomorphic in $z$ for each fixed $y$. For every compact $K\subset U$, assume there exists an integrable $g_K:Y\to[0,\infty]$ such that $|f(z,y)|\le g_K(y)$ whenever $z\in K$ and $y\in Y$. Then

$$F(z)=\int_A f(z,y)\,d\mu(y)$$

is holomorphic throughout $U$. The integration set is fixed; no continuity in the integration variable is required.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): the domain is a connected open subset of the plane.
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): each slice in the integration variable is measurable for the stated sigma algebra.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the complex integral on $A$ is taken with the restricted measure; a singleton compact set already gives its absolute convergence.

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on a compact disk in $U$, continuity of each holomorphic slice and the common bound $g_K$ give continuity of $F$ by dominated convergence. For a rectangle in this disk, approximate the four oriented edge integrals by Riemann sums. Each sum of values of $f(\cdot,y)$ times increments is measurable in $y$, and its absolute value is bounded by the perimeter times $g_K(y)$. The integral of the finite sum equals the same sum for $F$. Dominated convergence therefore interchanges the boundary integral and the $A$-integral, without a finiteness assumption on $\mu(Y)$.
- [Cauchy–Goursat theorem for rectangles](../contour-integrals-over-rectangles/boundary-integral-eq-zero.md): for each $y$ the slice has zero integral around the rectangle. Thus so does $F$. On a small open rectangle about any point, integrate $F$ from a fixed base point along one horizontal and one vertical segment to define $P$. The zero rectangle integrals allow the two orders of travel to be exchanged. Hence for an increment $h$ the change in $P$ is the integral along the horizontal and vertical increments from $z$ to $z+h$. Subtracting $F(z)h$ gives an error bounded by $\sqrt2|h|$ times the maximum of $|F(w)-F(z)|$ on those segments. Continuity gives $P^\prime(z)=F(z)$.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](differentiable-on-has-f-power-series-on-ball.md): the holomorphic local primitive has a convergent complex power series on every smaller disk about its center. Its derivative there is given by the termwise derivative series and is holomorphic. This proves the local rectangle form of the Morera argument for $F$ at every point.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=334), AMS Graduate Studies in Mathematics 157 (2014), Appendix A.6. Holomorphy under the local majorant hypothesis is posed as an exercise in Problem A.22, (A.55), printed p. 322, with a hint to interchange the contour and measure integrals and apply Morera’s theorem.
