# Clades distinguish vertices in a rooted tree without unary vertices

Let $n\ge 1$ and let $T$ be a finite rooted tree whose leaves are labelled bijectively by $[n]=\{1,\ldots,n\}$. Every internal vertex has at least two children, possibly more. The clade $C(v)$ of a vertex $v$ is the set of labels of its descendant leaves. A vertex counts as its own descendant, so a leaf's clade consists of its own label.

Distinct vertices have distinct clades, and every internal vertex has a clade of at least two labels. The set $\mathcal N(T)$ of nontrivial clades consists of the clades of the internal vertices, including $[n]$ when the root is internal. Its cardinality is exactly the number of internal vertices. For $n=1$ the root is a leaf and $\mathcal N(T)$ is empty.

## Depends on

- [Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance](rooted-trees-on-labelled-leaves-and-their-clades.md)

## Proof depends on

- [Rooted tree (arborescence) in a digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-rooted-tree.md) — acyclicity, reachability from the root and uniqueness of the parent of each nonroot vertex
- [A nonempty finite acyclic digraph has a leaf](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/leaves-nonempty.md) — applied to the subtree of descendants of a vertex

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, [A linear time solution to the labeled Robinson–Foulds distance problem](https://doi.org/10.1093/sysbio/syac028), Syst. Biol. 71 (2022), 1391–1403, Notation and Concepts, p. 1392 (not read; unverified), for the convention that an internal vertex other than the root has degree at least $3$ and an internal root has degree at least $2$.

The main result is derived here.

## Related topics

- [Counting internal vertices of a leaf-labelled tree](counting-internal-vertices-of-a-leaf-labelled-tree.md) — bounds on the number of internal vertices and the total number of vertices
