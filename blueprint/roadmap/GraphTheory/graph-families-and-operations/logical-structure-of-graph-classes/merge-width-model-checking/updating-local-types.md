# The local-type invariant along a construction sequence

Encode a graph construction sequence by partitioned structures $A_1,\ldots,A_m$ on the same $n$ vertices, using the two binary relations for resolved edges and non-edges. Fix $q,w\in\mathbb N$ and put $r=2\rho(1,q)$. If the sequence has radius-$r$ width at most $w$, then after stage $t$ one can have all local types $\mathrm{ltp}_{1,q}(A_t,a)$, for $a\in V(A_t)$, in cumulative time $O_{q,w}(n^2t)$. In particular the final table takes $O_{q,w}(n^2m)$ time. The invariant is one local type **per vertex**, not one per part of the partition.

## Proof

Initially the Gaifman graph is edgeless and the part predicates are singletons. The local type follows from the vertex’s atomic information and the rank-$q$ information in the unary structure obtained by forgetting the parts and binary relations. For a merge, take the union of the two unary part predicates; for a resolve, insert the chosen binary relation on previously unresolved pairs of the specified parts. Each is a Gaifman-increasing modification of bounded order. The width assumption at the doubled radius holds on both sides, so the update computes types at the **same** rank. Materializing the next structure takes $O(n^2)$ time in the matrix representation of its binary relations, and the type update fits the same bound for fixed $q,w$. Induction over the operations gives the running time.

At the last stage the remaining part covers the vertices and all graph pairs are resolved. The local types thus give the information needed to evaluate an ordinary first-order graph formula $\varphi(x)$ of quantifier rank $q$ at every vertex. The same procedure in a fixed finite unary and binary signature $\sigma$ gives the $O_{\sigma,q,w}(n^2m)$ model-checking bound for partitioned structures in Theorem 5.3.

## Depends on

- [Construction sequences and their width](construction-sequences.md)
- [Distance rank and local types](distance-rank-and-types.md)

## Proof depends on

- [A finite set of local type codes](bounded-local-types.md)
- [Updating types when the Gaifman graph grows](gaifman-increasing-updates.md)

## Sources

- J. Dreier and S. Toruńczyk, “Merge-Width and First-Order Model Checking,” [STOC 2025](https://doi.org/10.1145/3717823.3718259); [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Section 5, Lemmas 5.2 and 5.4 and Theorem 5.3; Section 4.7, Proposition 4.19 and Remark 4.20.
