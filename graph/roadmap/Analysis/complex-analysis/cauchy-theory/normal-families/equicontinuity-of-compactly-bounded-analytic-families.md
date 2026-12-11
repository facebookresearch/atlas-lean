# Equicontinuity of analytic families bounded on compact subsets

Suppose $U\subseteq\mathbb C$ is nonempty and open, and every $f$ in a family $\mathcal F$ of maps $U\to\mathbb C$ has a complex derivative at each point of $U$. If $\mathcal F$ is bounded on compact subsets of $U$, then it is equicontinuous at every point: for each $a\in U$ and $\varepsilon>0$ there is a $\delta>0$ such that for every $f\in\mathcal F$ and every $z\in U$ with $|z-a|<\delta$, one has $|f(z)-f(a)|<\varepsilon$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open subsets of the plane.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the scalar field is $\mathbb C$.
- [Boundedness of a function family on compact subsets](boundedness-on-compact-subsets.md)
- [Equicontinuous set of functions into a uniform space](../../../../Topology/uniform-spaces/equicontinuity.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the norm on the complex line is the modulus.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): choose a smaller disc with compact closure inside the domain, so the family has a single bound there.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md)): if $|f|\le M$ on the closed disc of radius $r$ about $p$, the derivative Cauchy formula gives $|f^{\prime}|\le 4M/r$ on the concentric half-disc.
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): integrate $f^{\prime}$ along the segment from $p$ to $z$ in the half-disc to bound $|f(z)-f(p)|$ uniformly in the family.

## Expansion

Attach the first-derivative Cauchy integral formula on a smaller circle used in the proof of Theorem 6.2.2.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=154), version 1.10 (November 5, 2026), §6.2, equicontinuity step in the proof of Theorem 6.2.2, p. 154; Definition 6.1.3, p. 150, and the compact-set boundedness condition in Exercise 6.2.2, p. 155.
