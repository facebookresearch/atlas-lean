# Equicontinuity of locally bounded holomorphic families

Let $U\subseteq\mathbb C$ be open and let $\mathcal F$ be a locally bounded family of holomorphic functions $U\to\mathbb C$. At each $p\in U$, the family is equicontinuous: for every $\varepsilon>0$ some $\delta>0$ works for all $f\in\mathcal F$, so $|f(z)-f(p)|<\varepsilon$ whenever $z\in U$ and $|z-p|<\delta$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open subsets of the plane.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the scalar field is $\mathbb C$.
- [Local boundedness of a family of functions](boundedness-on-compact-subsets.md)
- [Equicontinuous set of functions into a uniform space](../../../../Topology/uniform-spaces/equicontinuity.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the norm on the complex line is the modulus.

## Proof depends on

- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): shrink the disc in the local bound so that the same bound holds on its closure. If $|f|\le M$ on the closed disc of radius $r$ about $p$, the derivative Cauchy formula gives $|f^{\prime}|\le 4M/r$ on the concentric half-disc.
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): integrate $f^{\prime}$ along the segment from $p$ to $z$ in the half-disc to bound $|f(z)-f(p)|$ uniformly in the family.

## Expansion

Attach the first-derivative Cauchy integral formula on a smaller circle used in the proof of Theorem 6.2.2.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=154), version 1.10 (November 5, 2026), §6.2, proof of Theorem 6.2.2, p. 154; equicontinuity at a point is Definition 6.1.3, p. 150.
