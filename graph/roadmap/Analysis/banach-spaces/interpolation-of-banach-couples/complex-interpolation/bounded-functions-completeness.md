# Completeness of bounded continuous functions

Let $X$ be a topological space and $(Y,d)$ a complete pseudometric space. The
space of continuous functions $X\to Y$ with bounded image is complete for the
uniform pseudometric

$$
d_\infty(f,g)=\sup_{x\in X} d(f(x),g(x)),
$$

where the distance is zero if $X$ is empty.

## Sources

- Mathlib, [`BoundedContinuousFunction.instCompleteSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Bounded/Basic.lean#L296 "BoundedContinuousFunction.instCompleteSpace").
