# Vertex and clade counts of a rooted tree on labelled leaves

Let $T$ be a rooted tree on $[n]$ in which every internal vertex has at least two children. Then $T$ has at most $n-1$ internal vertices and at most $2n-1$ vertices. Distinct vertices of $T$ have distinct clades, and the clade of an internal vertex has at least two elements. In particular, $\mathcal N(T)$ has exactly as many members as $T$ has internal vertices.

## Depends on

- [Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance](rooted-trees-on-labelled-leaves-and-their-clades.md)

## Proof depends on

- [Rooted tree (arborescence) in a digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-rooted-tree.md) — every vertex other than the root has exactly one parent, so the edges are counted by the children of the internal vertices

## Expansion

A good expansion separates the count of the internal vertices, by counting the edges once through parents and once through children, from the injectivity of clades on vertices.

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, [A linear time solution to the labeled Robinson–Foulds distance problem](https://doi.org/10.1093/sysbio/syac028), Syst. Biol. 71 (2022), 1391–1403, Notation and Concepts, p. 1392, for the convention that every internal vertex other than the root has degree at least $3$ and the root at least $2$.

The main result is derived here.
