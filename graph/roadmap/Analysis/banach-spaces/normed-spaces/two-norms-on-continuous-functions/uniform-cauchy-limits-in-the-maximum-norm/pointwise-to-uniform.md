# Uniform convergence to a pointwise limit of a uniformly Cauchy family

Let $p$ be a filter on an index set $J$, let $S\subseteq X$, and let $F_j,f:X\to Y$, where $Y$ is a uniform space. Suppose that for every entourage $V$ there is $A\in p$ such that $(F_i(x),F_j(x))\in V$ for all $i,j\in A$ and every $x\in S$. Suppose also that for each $x\in S$, the values $F_j(x)$ converge to $f(x)$ along $p$.

Then $F_j$ converges to $f$ uniformly on $S$ along $p$: for every entourage $U$ there is $B\in p$ such that $(f(x),F_j(x))\in U$ for all $j\in B$ and $x\in S$. Completeness and separation of $Y$ are not required, because the pointwise limits are hypotheses.

## Sources

- The mathlib Community, *mathlib4*, [`UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/UniformConvergence.lean#L498-L502), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
