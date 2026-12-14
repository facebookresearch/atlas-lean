# Squeeze theorem for limits in an order topology

Let $X$ be a preordered set endowed with its order topology, $Y$ a set, and $\mathcal F$ a filter on $Y$. Suppose $g,f,h:Y\to X$ satisfy $g(y)\le f(y)\le h(y)$ for every $y\in Y$. If both $g$ and $h$ tend to $a\in X$ along $\mathcal F$, then $f$ tends to $a$ along $\mathcal F$.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §2.2, Lemma 2.2.1, p. 61 (real sequences). The declaration below gives the order-topology and filter formulation.
- [Mathlib, `tendsto_of_tendsto_of_tendsto_of_le_of_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Basic.lean#L231).
