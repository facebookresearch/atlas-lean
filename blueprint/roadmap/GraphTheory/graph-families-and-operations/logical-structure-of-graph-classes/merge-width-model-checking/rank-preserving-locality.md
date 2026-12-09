# Rank-preserving locality

Fix $k,q,\ell\in\mathbb N$ with $\ell\leq k$. Let $A,B$ be binary relational structures over the same signature, with equal $(k,q)$-scatter types. For $\ell$-tuples $\bar a$ in $A$ and $\bar b$ in $B$, equality of their local $(k,q)$-types implies equality of their full $(k,q)$-types. This is the local-to-global direction of the locality theorem. In particular, within a single construction stage, vertices with the same local type have the same full type. Across stages one cannot discard the scatter-type hypothesis.

The **scatter type** supplies information about witnesses far from the tuple. For $q>0$, take each integer $1\leq s\leq\rho(k,q)$ and each one-variable formula $\psi(x)$ of distance rank $(k+1,q-1)$. Among its satisfying vertices choose an inclusionwise maximal set subject to two constraints: pairwise distances are greater than $s$, and the size is at most $k+q$. The entry for $(s,\psi)$ is the size of that set. It need not be a maximum packing. The choice can be fixed by greedy selection in a vertex order; at $q=0$ the table has no entries. Local and full types in the theorem are compared with their predicate names, not merely up to renaming.

## Depends on

- [Distance rank and local types](distance-rank-and-types.md)

## Proof depends on

## Expansion

Separate the global, local and strongly local Ehrenfeucht–Fraïssé games (Lemmas 4.10–4.12). The missing step is Lemma 4.13: use equality of scatter types and the scattered-set comparison of Lemma 4.16 to answer a move far from every previously chosen vertex. A win in the resulting global game gives equality of types at the original distance rank.

## Sources

- J. Dreier and S. Toruńczyk, “Merge-Width and First-Order Model Checking,” [STOC 2025](https://doi.org/10.1145/3717823.3718259); [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Theorem 4.1, Section 4.2 (scatter types), and Sections 4.3–4.6.
