# Harmonicity of the lower Perron envelope

Let $\Omega$ be a bounded open subset of $\mathbb R^n$, $n\ge 1$, and $f:\partial\Omega\to\mathbb R$ continuous. Take all continuous $v:\overline\Omega\to\mathbb R$ that are subharmonic on $\Omega$ in the spherical sub-mean sense and satisfy $v|_{\partial\Omega}\le f$. For each $x\in\overline\Omega$, let $P_f(x)$ be the supremum of $v(x)$ over these functions.

The lower Perron envelope $P_f$ is harmonic on $\Omega$. At each boundary point $\xi$, its value satisfies $P_f(\xi)\le f(\xi)$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous subharmonic function on an open subset of $\mathbb{R}^n$](continuous-subharmonic-function.md)

## Proof depends on

- [Harmonic lifting on a ball](harmonic-lifting-on-a-ball.md)
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md) — comparison of the harmonic replacements on a ball.
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Expansion

- Prove that if $\Omega\subseteq\mathbb R^n$ is bounded and open and $u$ is continuous on $\overline\Omega$ and [subharmonic](continuous-subharmonic-function.md) on $\Omega$, then $\max_{\overline\Omega}u=\max_{\partial\Omega}u$ (Driver, 2003, Corollary 43.24, p. 913).
- Prove that the pointwise maximum of finitely many continuous [subharmonic](continuous-subharmonic-function.md) functions on an open set $\Omega\subseteq\mathbb R^n$ is continuous and subharmonic on $\Omega$ (Driver, 2003, proof of Theorem 43.37, item 3, p. 927).
- Prove that if $u_k$ are [harmonic](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md) functions on an open set $\Omega\subseteq\mathbb R^n$ with $\sup_k\int_K|u_k|\,dm<\infty$ (a [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md) against Lebesgue measure $m$) for every [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) $K\subseteq\Omega$, then a subsequence converges uniformly on [compact subsets](../../../Topology/compactness/compact-subsets/compact-subset.md) of $\Omega$ to a harmonic function (Driver, 2003, Corollary 43.18, p. 910).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UCSD lecture notes, June 9, 2003, §43.5, equation (43.44), p. 926, and Theorem 43.37, pp. 927–928; §43.1, Corollary 43.18 and Definition 43.19, p. 910, and Corollary 43.24, p. 913.
- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis lecture notes, revision of June 18, 2014, §4.13, “Perron’s method,” p. 117 (overview).

## Related topics

- [Upper Perron solution](upper-perron-solution.md) — the infimum over superharmonic majorants, rather than the supremum over continuous minorants.
- [Superharmonic functions](is-superharmonic-on.md)
- [Is Continuous Subharmonic On](../subharmonic-functions/is-continuous-subharmonic-on.md)
- [Max](../subharmonic-functions/max.md) — the finite-maximum step for two planar functions.
