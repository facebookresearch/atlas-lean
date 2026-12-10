# Bolzano–Weierstrass in a proper pseudometric space

Let $(X,d)$ be a proper pseudometric space, meaning that its closed balls are compact. Suppose $S\subseteq X$ is bounded and $u_n\in S$ for every $n\ge0$. There exist a point $a$ of the closure of $S$ and a strictly increasing map $i$ from the nonnegative integers to themselves such that $u_{i(k)}\to a$ as $k\to\infty$.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §2.3, Theorem 2.3.8, p. 78 (bounded real sequences). The proper-space formulation, including the location of the limit in the closure, is the declaration below.
- [Mathlib, `tendsto_subseq_of_bounded`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Sequences.lean#L39).
