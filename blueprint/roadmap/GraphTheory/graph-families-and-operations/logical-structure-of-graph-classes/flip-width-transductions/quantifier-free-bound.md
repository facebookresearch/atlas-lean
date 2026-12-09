# The quantifier-free interpretation bound

Let $r,c\ge 1$ be integers, $G$ a finite simple graph with one of $c$ colors assigned to each vertex, and $\varphi(x,y)$ a quantifier-free formula using equality, adjacency and the color predicates. Join distinct $u,v$ in $\varphi(G)$ if $\varphi(u,v)$ or $\varphi(v,u)$ holds in $G$. Then

$$
\mathrm{fw}_r(\varphi(G))\le c\,\mathrm{fw}_r(G).
$$

Thus the radius does not grow, and the interpretation bound admits $T_0(k)=k$.

## Proof

Put $k=\mathrm{fw}_r(G)$, and consider an input $k$-flip $G'$. Refine its partition by the original colors, giving at most $kc$ parts. For distinct nonadjacent vertices of $G'$, their refined parts determine their original adjacency (it is precisely the flip bit of their parts), both colors, and hence every atom of $\varphi$ in either order. On each unordered pair of refined parts, including a part paired with itself, all such nonedges therefore have the same adjacency in $\varphi(G)$. Flip that pair of parts in $\varphi(G)$ if it contains such a nonedge that became an edge. The resulting graph has no edge outside $G'$. Apply strategy transfer with $s=1$: every output edge is itself an input edge.

## Depends on

- [Flip-width](../flip-width.md)
- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)

## Proof depends on

- [Transferring a flipper strategy along short paths](strategy-transfer.md)

## Sources

- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023. Full version, arXiv:2302.00352v3, Theorem 8.2 (the $q=0$ clause), the rank-zero bound after Corollary 8.7, and the part-and-color construction in Lemma H.3.
