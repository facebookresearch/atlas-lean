# Classes of bounded expansion, clique-width or twin-width have bounded flip-width

Bounded flip-width is a common generalization of the sparse notion of bounded expansion and of the dense notion of bounded twin-width.

A graph class is *weakly sparse* if it excludes some biclique $K_{t,t}$ as a subgraph. A graph is *$d$-degenerate* if some total order of its vertices gives every vertex at most $d$ neighbours before it; the degeneracy of a graph is the least such $d$. For $r \ge 0$ let $\tilde\nabla_r(G)$ be the maximum average degree $2|E(H)|/|V(H)|$ of graphs $H$ some subdivision of which, with every edge replaced by a path of length at most $r + 1$, is a subgraph of $G$; a class has *bounded expansion* if $\sup_{G} \tilde\nabla_r(G) < \infty$ for every $r \ge 1$. An uncontraction sequence of $G$ is a sequence of partitions of $V(G)$ from the one-part partition to the partition into singletons, each obtained from the previous by splitting one part in two; two parts $X, Y$ are joined in the red graph when the pairs between them are neither all edges nor all non-edges. $G$ has *twin-width* at most $d$ if some uncontraction sequence keeps every red graph of maximum degree at most $d$.

**Theorem (Toruńczyk).** Let $\mathcal{C}$ be a graph class and $\mathrm{fw}_r$ the radius-$r$ [flip-width](flip-width.md).

1. $\mathcal{C}$ has bounded degeneracy if and only if it is weakly sparse and $\mathrm{fw}_1(\mathcal{C}) < \infty$.
2. $\mathcal{C}$ has bounded [tree-width](../../planar-graphs-and-minors/tree-width/has-treewidth-at-most.md) if and only if it is weakly sparse and $\mathrm{fw}_\infty(\mathcal{C}) < \infty$.
3. $\mathcal{C}$ has bounded expansion if and only if it is weakly sparse and has bounded flip-width.
4. $\mathcal{C}$ has bounded [clique-width](../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most.md) if and only if $\mathrm{fw}_\infty(\mathcal{C}) < \infty$.
5. Every class of bounded twin-width has bounded flip-width.

**Background remarks (not part of the statement).**

- Item 5 is a class bound: fixing the radius and a bound on twin-width gives a uniform bound on flip-width. The asymptotic estimate in Theorem 7.1 should not be evaluated literally at twin-width $1$: the six-vertex path has twin-width $1$ and radius-$1$ flip-width $3$.
- The converse of item 5 fails: the class of subcubic graphs has bounded expansion, hence bounded flip-width, but unbounded twin-width.
- For classes of totally ordered graphs, bounded twin-width and bounded flip-width coincide.
- Classes of bounded expansion and classes of bounded twin-width are incomparable, and bounded flip-width contains both.

## Depends on

- [Flip-width](flip-width.md)
- [Tree-width at most $k$](../../planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Clique-width at most $k$](../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most.md)

## Proof depends on

- [Flip-width](flip-width.md)
- [Tree-width at most $k$](../../planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Clique-width at most $k$](../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most.md)

## Expansion

Each item is a separate result and should get its own page; definition pages are needed for weakly sparse classes, degeneracy, bounded expansion (shallow topological minors) and twin-width. A quantitative version of item 5 needs explicit constants and a separate treatment of twin-width $0$ and $1$; the source's argument passes through the shatter function of the neighbourhood set system and a cited bound on that function for graphs of twin-width $d \ge 1$. The proofs rely on forbidden induced subgraph characterizations of $K_{t,t}$-free graphs of small degeneracy, tree-width or expansion (runner strategies), well-linked sets for clique-width, and contraction sequences as flipper strategies. The subcubic counterexample rests on a cited result on twin-width of cubic graphs.

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS 2023, 663–700, [doi:10.1109/FOCS57990.2023.00045](https://doi.org/10.1109/FOCS57990.2023.00045); read in the full version [arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3) (22 March 2024, [PDF](https://arxiv.org/pdf/2302.00352v3) and TeX source), whose numbering is cited here: Section 2, Theorems 2.5 (items 1–3, with Theorem 6.1, Corollary 6.2 and Theorem 6.3), 2.6 (Theorem 5.17), 2.7 and 2.8 (Theorem 7.3, ordered graphs) and the remark that bounded expansion and bounded twin-width are incomparable; Section 3.2 (degeneracy and Definition 3.1, bounded expansion via shallow topological minors); Section 7 (uncontraction sequences, red graphs, twin-width, Theorem 7.1 on p. 30 and its bounded-class consequence, and the subcubic counterexample); Appendix G.1 (pp. 64–66; proof of Theorem 7.1, with the neighbourhood-complexity bound Theorem G.1 stated for twin-width $d \ge 1$).
