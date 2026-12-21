# Cauchy–Goursat on a filled triangle

Let $T$ be the closed triangle spanned by three noncollinear points in the complex plane. Let $U$ be an open set containing all of $T$, and let $f:U\to\mathbb C$ be holomorphic. Then

$$\int_{\partial T} f(z)\,dz=0.$$

The boundary integral is the sum over the three directed edges in counterclockwise order. It is the filled triangle, not just these edges, that must lie in $U$. No continuity assumption on $f'$ is needed.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): complex differentiability is assumed at every point of the open neighborhood.
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md): take the convex hull of the three vertices to form the filled triangle.
- [Closed segment in the plane](../../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/segment.md): for an edge from $a$ to $b$, use $z(t)=a+t(b-a)$ for $0\le t\le1$; its contribution is $(b-a)\int_0^1 f(z(t))\,dt$.

## Proof depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): join the three edge midpoints, directing all four smaller triangles counterclockwise. An internal edge appears twice in opposite directions, so its two integrals cancel.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): on each original edge, split its continuous parameter integrand into its restrictions to the two half intervals, set to zero elsewhere. Adding the two integrals recovers the original edge integral. Thus the sum of the four triangle integrals equals the parent integral. If its modulus is $c$, some child has integral of modulus at least $c/4$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the closed bounded triangle $T$ is compact. Repeat the selection to obtain nested closed triangles $T_j$, starting at $T_0=T$, with integral of modulus at least $c/4^j$. Each is similar to its parent at half the scale, so its perimeter and diameter are $L/2^j$ and $D/2^j$, where $L$ and $D$ are those of $T$.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): if the intersection were empty, the complements of the $T_j$ would form a relatively open cover of $T$ with a finite subcover, contradicting nesting and nonemptiness. The diameters tend to zero, so the intersection contains just one point $a$.
- [Complex derivative at a point](../cauchy-riemann-equations/complex-derivative.md): let $g(z)=f(z)-f(a)-f'(a)(z-a)$. For each $\varepsilon>0$, differentiability at $a$ gives $|g(z)|\le\varepsilon|z-a|$ throughout a sufficiently small neighborhood of $a$, including $a$ itself.
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): the affine term removed from $f$ has primitive $f(a)(z-a)+\tfrac12 f'(a)(z-a)^2$. Its endpoint differences around the three edges of $T_j$ telescope to zero; the boundary integrals of $f$ and $g$ therefore agree.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): for all sufficiently large $j$, $T_j$ is in the chosen neighborhood and $|g|\le\varepsilon D/2^j$ there. Apply the estimate separately to its three affine edges, whose speeds on $[0,1]$ are their lengths. Summing gives $c/4^j\le\varepsilon DL/4^j$. Since $\varepsilon$ was arbitrary, $c=0$.

## Related topics

- [Cauchy–Goursat theorem for rectangles](../contour-integrals-over-rectangles/boundary-integral-eq-zero.md): the corresponding rectangle theorem integrates over four axis-parallel sides and permits values in a complex Banach space.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=63), v1.10 (November 5, 2026), §3.2, Definition 3.2.8 and the boundary convention, pp. 62–63; Theorem 3.2.9 and its nested-triangle proof, pp. 63–65. The vanishing affine contribution is the polynomial case used on p. 64. The estimate here applies the differentiability remainder directly on the shrinking edges; p. 65 instead chooses a boundary point by the integral mean-value theorem.
