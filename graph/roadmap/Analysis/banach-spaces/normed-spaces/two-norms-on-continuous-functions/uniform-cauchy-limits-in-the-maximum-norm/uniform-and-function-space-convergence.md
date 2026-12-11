# Uniform convergence on a compact domain

Let $X$ be a compact topological space, $Y$ a uniform space, and $p$ a filter on an index set $J$. For continuous maps $F_j,f:X\to Y$, the family $F_j$ converges along $p$ to $f$ in the compact-open topology on $C(X,Y)$ if and only if it converges uniformly on $X$ along $p$. In the latter condition, for each entourage $V$ of $Y$, one set $A\in p$ satisfies $(f(x),F_j(x))\in V$ for every $j\in A$ and every $x\in X$.

## Sources

- The mathlib Community, *mathlib4*, [`ContinuousMap.tendsto_iff_tendstoUniformly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/CompactConvergence.lean#L333-L338), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
