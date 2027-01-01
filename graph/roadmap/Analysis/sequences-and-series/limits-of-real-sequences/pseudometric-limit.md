# Convergence along tails in a pseudometric space

Let $(X,d)$ be a pseudometric space and $I$ a nonempty partially ordered set in which each pair has a least upper bound. For a family $(u_i)_{i\in I}$ in $X$ and a point $a\in X$, the family converges to $a$ along the filter of upper tails of $I$ if and only if for every real $\varepsilon>0$ there is an $N\in I$ such that $d(u_i,a)<\varepsilon$ for every $i\in I$ with $i\ge N$.

## Sources

- [Mathlib, `Metric.tendsto_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L911-L914).
