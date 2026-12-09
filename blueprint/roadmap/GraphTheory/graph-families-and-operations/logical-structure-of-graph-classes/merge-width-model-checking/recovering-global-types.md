# Recovering all vertex types in a fixed signature

Fix $k\geq 1$, $q\in\mathbb N$ and a finite signature $\sigma$ of unary and binary relations. Given a $\sigma$-structure $A$ and the named local $(k,q)$-type of every vertex, one can compute the full $(k,q)$-types of **all** vertices together in time $O_{k,q,\sigma}(|V(A)|+|E(A)|)$, where $E(A)$ is the Gaifman edge set.

## Proof idea

When $q>0$, restrict the local types to rank $(k+1,q-1)$ and recursively recover the full types at that rank. They identify the vertices satisfying each one-variable formula needed for the scatter table. A greedy search builds each capped scattered set: after selecting a vertex, exclude its closed ball of the prescribed radius. The cap, the radii and the number of formulas up to equivalence depend only on the fixed parameters. For $q=0$ no scatter entries are needed. Rank-preserving locality now gives one full type for each realized pair consisting of a local type and a scatter table. A fixed lookup table suffices; this is not a uniform construction of the lookup table as the parameters vary.

## Depends on

- [Distance rank and local types](distance-rank-and-types.md)

## Proof depends on

- [Rank-preserving locality](rank-preserving-locality.md)
- [A finite set of local type codes](bounded-local-types.md)

## Sources

- J. Dreier and S. Toruńczyk, “Merge-Width and First-Order Model Checking,” [STOC 2025](https://doi.org/10.1145/3717823.3718259); [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Lemma 4.2 and its proof in Section 4.2, Observations 4.3 and 4.5–4.8.
