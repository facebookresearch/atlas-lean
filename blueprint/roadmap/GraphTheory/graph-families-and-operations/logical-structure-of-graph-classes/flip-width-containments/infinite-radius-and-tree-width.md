# Infinite-radius flip-width and tree-width

A class $\mathcal C$ of finite simple graphs has bounded tree-width if and only if it is weakly sparse and there is a constant $k$ with $\mathrm{fw}_\infty(G)\le k$ for all $G\in\mathcal C$.

## Proof idea

Bounded tree-width gives both bounded degeneracy and bounded clique-width. The former excludes a fixed biclique; the latter bounds infinite-radius flip-width. In the other direction, the infinite-radius bound first gives bounded clique-width. It is the common excluded biclique that lets the Gurski–Wanke comparison turn this into bounded tree-width. The exclusion cannot be dropped: one flip inside the sole part makes any clique edgeless, whereas arbitrarily large cliques have unbounded tree-width.

## Depends on

- [Tree-width at most $k$](../../../planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Weak sparsity](weak-sparsity.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Infinite-radius flip-width and clique-width](infinite-radius-and-clique-width.md)
- [Radius-one flip-width and degeneracy](radius-one-and-degeneracy.md)

## Expansion

State the degeneracy bound from a tree-decomposition and the comparison between tree-width and clique-width on classes excluding a fixed $K_{t,t}$ as a subgraph. Apply the latter only after establishing weak sparsity; it is not an equivalence on arbitrary classes.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorem 2.5(2), Corollary 6.2 and the comparison cited immediately before it; Example 5.8 for cliques.
- F. Gurski and E. Wanke, *The tree-width of clique-width bounded graphs without $K_{n,n}$*, Graph-Theoretic Concepts in Computer Science, 2000, 196–205.
