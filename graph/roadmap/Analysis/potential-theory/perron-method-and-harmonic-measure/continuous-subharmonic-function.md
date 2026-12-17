# Continuous subharmonic function on an open subset of $\mathbb{R}^n$

Let $\Omega$ be open in $\mathbb{R}^n$, with $n\ge 1$, and let $u:\Omega\to\mathbb{R}$ be continuous. The function $u$ is **subharmonic** on $\Omega$ if, for each $x\in\Omega$, there is a radius $r_x>0$ with $B(x,r_x)\subseteq\Omega$ such that for every $0<r<r_x$, the average of $u$ on the sphere $\partial B(x,r)$ with respect to surface measure is at least $u(x)$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Expansion

- Define the surface measure $\sigma$ on the Borel sets of the unit sphere $S^{n-1}$ by $\sigma(E)=n\,m(\{r\omega:0<r\le1,\ \omega\in E\})$, where $m$ is Lebesgue measure on $\mathbb R^n$ (Driver, 2003, part 1, §9.4, Definition 9.34, p. 217).
- Define the average $\fint_{\partial B(x,r)}u\,d\sigma$ of $u$ on the sphere $\partial B(x,r)$ as $\sigma(\partial B(x,r))^{-1}\int_{\partial B(x,r)}u\,d\sigma$, where $\sigma$ also denotes surface measure on $\partial B(x,r)$ (Driver, 2003, Chapter 43, Notation 43.4, p. 899).
- Prove that $\int_{\partial B(x,r)}u\,d\sigma=r^{n-1}\int_{S^{n-1}}u(x+r\omega)\,d\sigma(\omega)$ for every continuous $u$ on $\partial B(x,r)$ (used without proof in Driver, 2003, Chapter 43, proof of Theorem 43.5, p. 901).

## Sources

- Bruce K. Driver, *Analysis Tools with Applications*, UCSD lecture notes, June 9, 2003, [§43.1, Definition 43.19, p. 910](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), and [§9.4, Definition 9.34, p. 217](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf) for surface measure on the unit sphere.

## Related topics

- [Is Continuous Subharmonic On](../subharmonic-functions/is-continuous-subharmonic-on.md) — the planar definition by comparison with harmonic functions on discs.
- [Superharmonic functions](is-superharmonic-on.md)
