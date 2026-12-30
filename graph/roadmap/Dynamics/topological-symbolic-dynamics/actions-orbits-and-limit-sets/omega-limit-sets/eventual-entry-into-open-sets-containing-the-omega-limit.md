# Eventual entry into open sets containing the omega-limit

Let $T$ and $X$ be sets, let $F$ be a filter on $T$, let $S\subseteq X$, and let $u:T\times X\to Y$ be a map into a Hausdorff space $Y$. The set $S$ may be empty and $F$ may be the improper filter. Suppose there are a compact set $K\subseteq Y$ and a set $U_0\in F$ such that $u(t,x)\in K$ for all $t\in U_0$ and $x\in S$. Write

$$
\omega_F(u,S)=\bigcap_{U\in F}\overline{\{u(t,x):t\in U,\ x\in S\}}.
$$

For every open set $V\subseteq Y$ containing $\omega_F(u,S)$, there is a set $U\in F$ such that $u(t,x)\in V$ for every $t\in U$ and every $x\in S$.

## Sources

- Pinned Mathlib: [`eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/OmegaLimit.lean#L254-L261), with [`omegaLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/OmegaLimit.lean#L50-L51).
