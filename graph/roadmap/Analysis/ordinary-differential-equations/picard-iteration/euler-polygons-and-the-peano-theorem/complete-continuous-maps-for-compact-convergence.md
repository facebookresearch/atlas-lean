# Completeness of continuous maps for compact convergence

Let $X$ be a topological space in which a set $U\subseteq X$ is open if and only if $U\cap K$ is open in the subspace $K$ for every compact subset $K$ of $X$. Let $Y$ be a complete uniform space.

Give the set $C(X,Y)$ of continuous maps from $X$ to $Y$ the uniformity of convergence on compact sets. A basis of entourages consists of the sets

$$
\{(f,g)\in C(X,Y)^2 : (f(x),g(x))\in V\text{ for every }x\in K\},
$$

where $K\subseteq X$ is compact and $V$ is an entourage of $Y$. Then $C(X,Y)$ is complete: every proper Cauchy filter on it converges. No separation or nonemptiness assumption is imposed on either space.

## Sources

- Mathlib: [ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/CompactConvergence.lean#L435-L441 "ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace").
