# A finite set of local type codes

Fix $k\geq 1$, $q,w\in\mathbb N$ and a finite binary relation vocabulary $\sigma_2$. Suppose at most $w$ unary predicates are reached within Gaifman distance $\rho(k,q)$ of each vertex of a structure $A$. After injectively renaming the predicates reachable from a vertex into the slots $U_1,\ldots,U_w$, its local $(k,q)$-type has a code in a finite set depending only on $k,q,w,\sigma_2$. The bound is on codes **after renaming**, not on the total number of part names appearing along a construction sequence.

## Proof

The reduct for one vertex uses only its occupied slots and the fixed binary vocabulary. For a fixed vocabulary and tuple length there are finitely many formulas of distance rank $(k,q)$ up to equivalence. At quantifier depth zero there are finitely many atoms with the permitted variables and radii, hence finitely many Boolean functions of them. At the next depth, add the finitely many quantified representatives from the preceding depth before taking Boolean combinations. A type records which representatives are true. There are only finitely many choices of occupied slots, so the same finite set of codes works for every vertex. The correspondence between its slots and the actual unary predicates is kept with the code.

## Depends on

- [Distance rank and local types](distance-rank-and-types.md)

## Proof depends on

## Sources

- J. Dreier and S. Toruńczyk, “Merge-Width and First-Order Model Checking,” [STOC 2025](https://doi.org/10.1145/3717823.3718259); [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Observation 4.3 and Remarks 4.4 and 4.20 (reindexing the reachable unary predicates).
