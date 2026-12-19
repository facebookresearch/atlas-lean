# Hurwitz’s theorem on zeros in a disc

Let $U\subseteq\mathbb C$ be open. Suppose that the holomorphic functions $f_n:U\to\mathbb C$ converge to $f$ uniformly on every compact subset of $U$. Fix $a\in\mathbb C$ and $r>0$ with $\{z:|z-a|\le r\}\subseteq U$. If $f$ is nonzero everywhere on $|z-a|=r$, then there is an $N\ge 1$ such that, for each $n\ge N$, the zero counts of $f_n$ and $f$ in $|z-a|<r$ agree, counting each zero with its multiplicity.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open subsets of the complex plane.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): a function on an open subset of the plane is holomorphic if it has a complex derivative at each point.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): the compact sets on which convergence is required.
- [Closed Disc](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md): the closed disc required to lie in $U$.
- [Circle in the plane](../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md): the circle on which $f$ must not vanish.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the disc in which zeros are counted.
- [Multiplicity of a root of $f = w$](../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): multiplicity at target value zero.

## Proof depends on

- [Locally uniform limits of holomorphic functions are holomorphic](../locally-uniform-limit-of-holomorphic.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): compactness of the boundary circle.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the minimum of the modulus on the boundary circle.
- [Rouché's theorem on a disc](../isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md): compact-uniform convergence on the circle eventually gives $|f_n-f|<\min_{|z-a|=r}|f(z)|$ there. Apply the theorem to $f$ and $f_n-f$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=142), version 1.10 (November 5, 2026), §5.4.3, Theorem 5.4.6, p. 142, specialized to a positively oriented circle; the disc formulation is discussed on p. 143.
