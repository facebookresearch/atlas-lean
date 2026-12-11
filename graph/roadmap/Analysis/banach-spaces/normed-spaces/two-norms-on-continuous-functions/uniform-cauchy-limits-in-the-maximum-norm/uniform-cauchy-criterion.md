# The uniform Cauchy criterion in a pseudometric space

Let $J$ be a nonempty join-semilattice, $S$ a subset of a set $X$, and $(Y,d)$ a pseudometric space. A family of functions $F_j:X\to Y$ is uniformly Cauchy on $S$ along the tails of $J$ if and only if for each $\varepsilon>0$ there is a single $N\in J$ such that

$$d(F_m(x),F_n(x))<\varepsilon \qquad(m\ge N,\ n\ge N,\ x\in S).$$

The index $N$ does not depend on $x$. No topology on $X$ or continuity of the functions is assumed.

## Sources

- The mathlib Community, *mathlib4*, [`Metric.uniformCauchySeqOn_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Cauchy.lean#L68-L91), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
