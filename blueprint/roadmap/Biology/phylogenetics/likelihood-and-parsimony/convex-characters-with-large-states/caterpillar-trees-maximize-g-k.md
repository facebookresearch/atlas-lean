# Caterpillar trees maximize g_k

This page asks which unrooted binary tree on $n$ taxa has the most convex characters in which every state contains at least $k$ taxa.

**Definitions.** Let $\mathcal T$ be an unrooted binary phylogenetic tree with $n$ labelled leaves (taxa). A *character* is a partition of the taxa into states; it is *convex* if the minimal subtrees spanning the different states are vertex-disjoint (the character evolves on $\mathcal T$ with no homoplasy). For $k\ge1$ let $g_k(\mathcal T)$ be the number of convex characters in which every state contains at least $k$ taxa. Two taxa form a *cherry* if they have a common neighbour in the tree. A *caterpillar* $\mathrm{Cat}_n$ is a tree on $n$ taxa with exactly two cherries; the unique trees on 1, 2 or 3 taxa are also regarded as caterpillars.

**Theorem.** For all $k\ge1$ and every tree $\mathcal T$ on $n$ taxa, $g_k(\mathcal T)\le g_k(\mathrm{Cat}_n)$.

## Expansion

An induction that *linearizes* subtrees (replacing a subtree by a caterpillar segment) compares an arbitrary tree with the caterpillar, giving the maximum.

## Sources

- Steven Kelk and Ruben Meuwese, "Sharp Upper and Lower Bounds on a Restricted Class of Convex Characters", The Electronic Journal of Combinatorics 29 (2022), P1.50, <https://doi.org/10.37236/10589>; numbering as in arXiv:2107.10871: Theorem 6 (Section 3).
