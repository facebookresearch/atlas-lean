# Pointwise Cauchy values of a uniformly Cauchy family

Let $J$ be a nonempty join-semilattice, $S\subseteq X$ a subset of a set, and $Y$ a uniform space. Suppose the functions $F_j:X\to Y$ are uniformly Cauchy on $S$ along the tails of $J$: for every entourage $V$ of $Y$ there is an $N\in J$ such that $(F_m(y),F_n(y))\in V$ for all $m,n\ge N$ and $y\in S$. For each $x\in S$, the net $(F_j(x))_{j\in J}$ is Cauchy in $Y$.

## Sources

- The mathlib Community, *mathlib4*, [`UniformCauchySeqOn.cauchySeq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/UniformConvergence.lean#L571-L576), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
