# Counting internal vertices of a leaf-labelled tree

Let $n\ge 1$ and let $T$ be a finite rooted tree whose leaves are labelled bijectively by $[n]=\{1,\ldots,n\}$. A leaf has no children. Every other vertex is internal and has at least two children, possibly more.

If $i$ is the number of internal vertices of $T$, then $i\le n-1$ and the total number of vertices is at most $2n-1$. For $n=1$ the root is the only vertex and $i=0$.

## Depends on

- [Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance](rooted-trees-on-labelled-leaves-and-their-clades.md)

## Proof depends on

- [Rooted tree (arborescence) in a digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-rooted-tree.md) — the root has no parent and every other vertex has exactly one

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, [A linear time solution to the labeled Robinson–Foulds distance problem](https://doi.org/10.1093/sysbio/syac028), Syst. Biol. 71 (2022), 1391–1403, Notation and Concepts, p. 1392 (not read; unverified), for the convention that an internal vertex other than the root has degree at least $3$ and an internal root has degree at least $2$.

The main result is derived here.
