# Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance

Let $n\ge1$ and $[n]=\{1,\ldots,n\}$. A rooted tree on $[n]$ is a finite rooted tree, with its edges directed from parent to child, whose leaves (the vertices with no child) are labelled by the elements of $[n]$, each label carried by exactly one leaf. The vertices with at least one child are its internal vertices, and here every internal vertex is required to have at least two children. For $n=1$ the tree is a single vertex, both its root and its leaf.

The clade $C(v)$ of a vertex $v$ is the set of labels of the leaves that are descendants of $v$, where $v$ counts as a descendant of itself. The clades of the internal vertices are the nontrivial clades, and $\mathcal N(T)$ denotes the set of nontrivial clades of $T$. The Robinson–Foulds distance of two rooted trees $T_1,T_2$ on $[n]$ is

$$
d_{\mathrm{RF}}(T_1,T_2)=\big|\mathcal N(T_1)\setminus\mathcal N(T_2)\big|+\big|\mathcal N(T_2)\setminus\mathcal N(T_1)\big| .
$$

## Depends on

- [Rooted tree (arborescence) in a digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-rooted-tree.md)

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, [A linear time solution to the labeled Robinson–Foulds distance problem](https://doi.org/10.1093/sysbio/syac028), Syst. Biol. 71 (2022), 1391–1403, Notation and Concepts, p. 1392, for trees on a label set, the convention that internal vertices other than the root have degree at least 3 and the root at least 2, and clades; The Robinson–Foulds distance (RF), pp. 1392–1393, for the distance as the size of a symmetric difference, there of the nontrivial bipartitions of unrooted trees.

## Related topics

- [Hierarchy on a finite set](is-hierarchy.md) — the clades of a rooted tree, together with the singletons, form a hierarchy
- [Robinson–Foulds distance](rf-dist.md) — the distance for unrooted binary trees
