# Boundedness of a Cauchy sequence

If $(u_n)_{n\ge0}$ is Cauchy in a pseudometric space $(X,d)$, then its range is bounded: for some real $B$, $d(u_m,u_n)\le B$ for every $m,n\ge0$.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §2.4, Proposition 2.4.4, p. 84 (real sequences). The declaration below treats pseudometric spaces.
- [Mathlib, `CauchySeq.isBounded_range`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Bounded.lean#L251).
