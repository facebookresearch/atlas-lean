# Completeness for uniform convergence on compact sets

Let $X$ be a topological space whose topology is determined by its compact subspaces: $U\subseteq X$ is open whenever $U\cap K$ is open in $K$ for every compact $K\subseteq X$. Let $Y$ be a complete uniform space. Then $C(X,Y)$ is complete for the uniformity of uniform convergence on compact subsets of $X$. Here a Cauchy filter of continuous maps has a limit in $C(X,Y)$; no separation condition on $Y$ is assumed.

## Sources

- The mathlib Community, *mathlib4*, [`ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/CompactConvergence.lean#L430-L441), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
