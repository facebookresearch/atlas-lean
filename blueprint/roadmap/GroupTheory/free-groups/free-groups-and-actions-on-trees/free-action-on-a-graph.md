# Free action of a group on a graph

Let a group $G$ act on an undirected simple graph $X=(V,E)$, with edges the two-element subsets $\{v,v'\}\in E$, by graph automorphisms. The action is **free** if no element $g\ne e$ fixes a vertex or an edge: for all $g\in G\setminus\{e\}$ we have $g\cdot v\ne v$ for every $v\in V$ and $\{g\cdot v,g\cdot v'\}\ne\{v,v'\}$ for every edge $\{v,v'\}\in E$.

The second condition excludes elements that swap the two endpoints of an edge (inversions) as well as elements fixing an edge pointwise.

## Expansion

Statement prerequisites:

- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Stabilizer of a point under a group action](../../permutation-groups/group-actions/stabilizer-group-action.md)

## Remarks

The source's claims beyond the statement above. Löh, *Geometric Group Theory* (version of July 29, 2022), Proposition 3.1.10 (Free actions on Cayley graphs), p. 59: "Let $G$ be a group and let $S$ be a generating set of $G$. Then the left translation action on the Cayley graph $\operatorname{Cay}(G, S)$ is free if and only if $S$ does not contain any elements of order 2."

## Background

- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md): for the Cayley-graph example (Löh, Proposition 3.1.10).

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Definition 3.1.8, Example 3.1.9 and Proposition 3.1.10.
