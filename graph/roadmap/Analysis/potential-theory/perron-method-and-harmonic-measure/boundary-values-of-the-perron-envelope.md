# Boundary values of the Perron envelope at barrier points

On a bounded open set $\Omega\subseteq\mathbb R^n$, $n\ge 1$, let $P_f$ be the lower Perron envelope of a continuous function $f:\partial\Omega\to\mathbb R$, formed from subharmonic minorants continuous on $\overline\Omega$. If $\xi\in\partial\Omega$ admits a subharmonic barrier, then

$$
\lim_{\substack{x\to\xi\\x\in\overline\Omega\setminus\{\xi\}}}P_f(x)=f(\xi).
$$

If there is a barrier at every point of $\partial\Omega$, there is exactly one $u\in C(\overline\Omega)\cap C^2(\Omega)$ that is harmonic in $\Omega$ and equals $f$ on $\partial\Omega$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Continuous subharmonic function on an open subset of $\mathbb{R}^n$](continuous-subharmonic-function.md)
- [Harmonicity of the lower Perron envelope](harmonicity-of-the-lower-perron-envelope.md)
- [Subharmonic barrier at a boundary point](subharmonic-barrier-at-a-boundary-point.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Uniqueness for the Dirichlet problem for Poisson's equation](../maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md)

## Expansion

- Prove that the sum of two continuous [subharmonic](continuous-subharmonic-function.md) functions on an open set $\Omega\subseteq\mathbb R^n$ is subharmonic (Driver, Remark 43.20, p. 911).
- Prove that if $\Omega\subseteq\mathbb R^n$ is nonempty, bounded and open and $u$ is continuous on $\overline\Omega$ and [subharmonic](continuous-subharmonic-function.md) on $\Omega$, then $\max_{\overline\Omega}u=\max_{\partial\Omega}u$ (Driver, Corollary 43.24, p. 913).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UCSD lecture notes, June 9, 2003, §43.5, equation (43.44), p. 926; Definition 43.38 and Theorem 43.41, p. 928, with proof on pp. 928–930; §43.1, Corollaries 43.24–43.25, p. 913.
- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis lecture notes, revision of June 18, 2014, §4.13, “Perron’s method,” p. 117 (overview).

## Related topics

- [Upper Perron solution](upper-perron-solution.md)
