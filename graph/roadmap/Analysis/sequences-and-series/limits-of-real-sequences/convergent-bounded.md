# Boundedness of a convergent sequence

If a sequence $(u_n)_{n\ge0}$ in a pseudometric space $(X,d)$ converges to some $x\in X$, its range is bounded: there is a real $B$ with $d(u_m,u_n)\le B$ for all $m,n\ge0$.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §2.1, Proposition 2.1.7, p. 54 (real sequences). The declaration below gives the pseudometric version.
- [Mathlib, `Metric.isBounded_range_of_tendsto`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Bounded.lean#L263).
