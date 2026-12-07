# Recurrence for g_k on caterpillar trees

This page asks how the number of convex characters in which every state contains at least $k$ taxa, counted on a caterpillar tree, changes as taxa are added to the caterpillar.

**Definitions.** Let $\mathcal T$ be an unrooted binary phylogenetic tree with $n$ labelled leaves (taxa). A *character* is a partition of the taxa into states; it is *convex* if the minimal subtrees spanning the different states are vertex-disjoint (the character evolves on $\mathcal T$ with no homoplasy). For $k\ge1$ let $g_k(\mathcal T)$ be the number of convex characters in which every state contains at least $k$ taxa. Two taxa form a *cherry* if they have a common neighbour in the tree. A *caterpillar* $\mathrm{Cat}_n$ is a tree on $n$ taxa with exactly two cherries; the unique trees on 1, 2 or 3 taxa are also regarded as caterpillars.

**Lemma.** For $n>k\ge2$, $g_k(\mathrm{Cat}_n)=g_k(\mathrm{Cat}_{n-1})+g_k(\mathrm{Cat}_{n-k})$.

## Expansion

If $\mathcal T$ has a split $A|B$ (an edge whose deletion separates the taxa into $A$ and $B$) with $|A|=k$, a $g_k$ character either has $A$ as a state (counted by $g_k(\mathcal T\setminus A)$, where $\mathcal T\setminus A$ is the tree restricted to the other taxa) or has a state strictly containing $A$, which after deleting one taxon $x\in A$ is a $g_k$ character of $\mathcal T\setminus\{x\}$; hence $g_k(\mathcal T)=g_k(\mathcal T\setminus A)+g_k(\mathcal T\setminus\{x\})$. Caterpillars always contain such a split with both remainders again caterpillars, giving the recurrence.

## Sources

- Steven Kelk and Ruben Meuwese, "Sharp Upper and Lower Bounds on a Restricted Class of Convex Characters", The Electronic Journal of Combinatorics 29 (2022), P1.50, <https://doi.org/10.37236/10589>; numbering as in arXiv:2107.10871: Lemma 4 (Section 3).
