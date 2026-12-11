# Completeness of bounded continuous maps into a closed Euclidean set

Let $X$ be a metric space and $F$ a closed subset of $\mathbb R^n$ with its Euclidean distance. Write $C_b(X,F)$ for the continuous maps $f:X\to F$ for which $\|f(x)\|_2$ is bounded as $x$ ranges over $X$. Give this space the supremum metric

$$
d_\infty(f,g)=\sup_{x\in X}\|f(x)-g(x)\|_2,
$$

with the supremum taken in the nonnegative extended reals (it is finite for bounded maps, and zero for an empty domain). Then $C_b(X,F)$ is complete: every $d_\infty$-Cauchy sequence converges uniformly to a bounded continuous map from $X$ to $F$. The difference in the formula is taken in $\mathbb R^n$; $F$ need not be a vector subspace.

## Depends on

- [Real $n$-space with the Euclidean norm](radial-sobolev-embedding/rn.md): the target inherits its distance from this space.
- [Closed set](../../Topology/topological-spaces/open-and-closed-sets/closed-set.md): closedness refers to the Euclidean topology on the ambient space.
- [Continuous map between topological spaces](../../Topology/topological-spaces/continuous-map.md): use the metric topology on $X$ and the subspace topology on $F$.
- [Extended supremum norm on a set](../sequences-and-series/convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): apply the supremum norm to the ambient difference $f-g$ on all of $X$.
- [Complete uniform space](../../Topology/uniform-spaces/complete-space.md): in this metric the completeness criterion is convergence of every Cauchy sequence.

## Proof depends on

- [Finite-dimensional subspaces are complete](../../Topology/topological-modules/complete-of-finite-dimensional.md): apply this to the whole of $\mathbb R^n$. Since $\|f_j(x)-f_k(x)\|_2\le d_\infty(f_j,f_k)$, each pointwise sequence has a limit $f(x)$. Passing $k$ to infinity in the uniform Cauchy bound gives a bound independent of $x$ on $\|f_j(x)-f(x)\|_2$. Thus the convergence is uniform, and one bounded $f_j$ bounds $f$ up to a fixed additive constant.
- [Uniform limits of continuous functions are continuous](../../Topology/uniform-spaces/uniform-limit-theorem.md): the ambient limit $f:X\to\mathbb R^n$ is continuous.
- [A point lies in the closure of a subset of a topological space iff every open set containing the point meets the subset](../../Topology/topological-spaces/closure-neighbourhood-characterization.md): the pointwise limit of values in $F$ lies in its closure, which equals $F$.

## Sources

- David R. Wilkins, *Course 221*, Trinity College Dublin, Michaelmas Term 2006, [§3.10, “Spaces of Bounded Continuous Functions on a Metric Space”](https://www.maths.tcd.ie/~dwilkins/Courses/221/Complete.pdf#page=19), Theorem 3.21 and proof, printed pp. 19–20, for the ambient Banach space, and Corollary 3.22, printed p. 20, for the closed target with the induced supremum metric.
- Pinned Mathlib: [completeness of bounded continuous maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Bounded/Basic.lean#L296 "BoundedContinuousFunction.instCompleteSpace") allows an arbitrary topological domain and a complete pseudometric target.
