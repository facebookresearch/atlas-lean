# Triangle integrals across the real axis in Schwarz reflection

Let $U\subseteq\mathbb C$ be a domain invariant under complex conjugation. Let $f$ be continuous on $U\cap\{\operatorname{Im}z\ge0\}$, holomorphic where $\operatorname{Im}z>0$ in $U$, and real-valued on $U\cap\mathbb R$. Keep $F(z)=f(z)$ on the closed upper side and put $F(z)=\overline{f(\bar z)}$ on the lower side.

For every nondegenerate closed filled triangle $T\subset U$, including one that crosses the real line,

$$\int_{\partial T}F(\zeta)\,d\zeta=0.$$

More precisely, cut $T$ along the real axis and triangulate the pieces of positive area. For each resulting triangle $S$ choose $\sigma=1$ on the upper side and $\sigma=-1$ on the lower side. Even if $S$ has a vertex or a whole edge on the axis, its positively oriented boundary integral is the limit of the zero boundary integrals on $S+\sigma i\varepsilon$ as $\varepsilon\downarrow0$. No holomorphy of $F$ on the axis is used in this test.

## Depends on

- [Real axis](real-axis.md): reflection fixes precisely the points of the real axis.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): the upper data are continuous on their domain with its relative topology, including the real trace.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the differentiability in the open upper half is complex differentiability.
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md): a filled triangle includes its interior and sides; its intersection with either closed half-plane is convex.

## Proof depends on

- [Is Piecewise C1 segment](../winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-segment.md): agreement on the axis makes $F$ continuous. On the lower open side the difference quotient at $z$ is the conjugate of the upper difference quotient at $\bar z$ with increment $\bar h$, so $F$ is holomorphic there too. Cutting the triangle gives convex polygons. Triangulate each by diagonals and sum the positively oriented side integrals. Every new interior segment is traversed twice in opposite directions with the same integrand, leaving exactly the original boundary integral.
- [Holomorphic functions of several variables are continuously differentiable](../../several-complex-variables/regularity-of-holomorphic-functions-of-several-v/cont-diff-on-one-of-differentiable-on-pi.md): for small $\varepsilon>0$, the translated filled triangle $S+\sigma i\varepsilon$ has a convex open neighborhood contained in $U$ and strictly on its chosen side: take a sufficiently small metric neighborhood of that compact convex triangle. There $F$ is holomorphic and in particular continuously real differentiable.
- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): on this convex neighborhood fix $a$ and define $P(z)=\int_0^1 (z-a)F(a+t(z-a))\,dt$. The integrand is jointly $C^1$ along these segments. Its derivative in $z$ acts by complex multiplication by $\frac{d}{dt}[tF(a+t(z-a))]$. Integration in $t$ gives complex multiplication by $F(z)$, so $P$ is a primitive of $F$ there.
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): apply the endpoint formula to the primitive on all three translated sides. The differences telescope to zero. Parametrizing those sides by translations of the original segments gives $0=\int_{\partial S}F(\zeta+\sigma i\varepsilon)\,d\zeta$.
- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../../Topology/topological-spaces/compact-iff-sequentially-compact.md): $F(\zeta+\sigma i\varepsilon)\to F(\zeta)$ uniformly for $\zeta\in\partial S$. Otherwise there would be points $\zeta_j$ and $\varepsilon_j\downarrow0$ with the error bounded away from zero. A subsequence of $\zeta_j$ converges on the compact boundary, and its translates converge to the same point in $U$, contrary to continuity.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): apply the contour estimate separately to the three straight sides: the change in their sum is bounded by the perimeter times the supremum of the translation error. This tends to zero, proving the claim for $S$ and then for $T$.

## Related topics

- [Continuous functions holomorphic off the coordinate axes are entire](differentiable-of-continuous-of-differen.md): the whole-plane removability theorem treats the union of both coordinate axes. Here the calculation is local to a triangle and supplies the Morera test for the reflected data.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=221), v1.10 (November 5, 2026), §10.1, proof of Theorem 10.1.1, pp. 220–221, especially Figure 10.1 and the translated-triangle integral on printed p. 221. The one-side zero integral is the filled-triangle case of Theorem 3.2.9, pp. 63–65. The local primitive calculation above verifies that input without assuming reflection across the line.
