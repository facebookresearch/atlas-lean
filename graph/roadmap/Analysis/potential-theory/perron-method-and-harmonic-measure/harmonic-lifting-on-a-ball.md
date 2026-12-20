# Harmonic lifting on a ball

Let $\Omega\subseteq\mathbb R^n$ be bounded and open, with $n\ge 1$, and let $v:\overline\Omega\to\mathbb R$ be continuous and subharmonic on $\Omega$ in the spherical sub-mean sense. Choose a ball $B=B(a,r)$ with $r>0$ and $\overline B\subseteq\Omega$. Form $L_Bv$ by keeping $v$ on $\overline\Omega\setminus B$ and replacing it inside $B$ by the unique harmonic function continuous on $\overline B$ with boundary values $v|_{\partial B}$.

Then $L_Bv$ is continuous on $\overline\Omega$ and subharmonic on $\Omega$, and $v\le L_Bv$ on $\overline\Omega$. For every such ball, $v(a)$ is at most the average of $v$ over $\partial B$ with respect to surface measure.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous subharmonic function on an open subset of $\mathbb{R}^n$](continuous-subharmonic-function.md)

## Proof depends on

- [Comparison of subharmonic and harmonic functions](subharmonic-comparison-with-harmonic-functions.md)

## Expansion

Attach the sphere mean-value formula and the Dirichlet solution on a Euclidean ball (Driver, Theorems 43.12 and 43.32).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UCSD lecture notes, June 9, 2003, §43.5, Notation 43.35 and Proposition 43.36(1)–(3), pp. 926–927; §43.1, Theorem 43.12, p. 904, and Definition 43.19, p. 910; §43.4, Theorem 43.32, p. 923.

## Related topics

- [Mean-value property of harmonic functions, and its converse](../maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md) — the ball-average formulation.
- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md) — harmonic extension from the boundary of a planar disc.
- [Is Continuous Subharmonic On](../subharmonic-functions/is-continuous-subharmonic-on.md) — the continuous planar comparison notion.
