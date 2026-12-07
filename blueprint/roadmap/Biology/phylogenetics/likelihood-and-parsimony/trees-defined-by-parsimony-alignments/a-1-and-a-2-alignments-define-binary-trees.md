# A_1- and A_2-alignments define binary trees

This page treats the smallest cases $k = 1$ and $k = 2$: does the set of binary characters with parsimony score exactly $k$ on a binary phylogenetic tree determine the tree, and for which numbers of leaves?

**Setting.** Let $X$ be a set of taxa. A *phylogenetic $X$-tree* is a connected acyclic graph without vertices of degree 2 whose leaves are bijectively labeled by $X$; it is *binary* if every vertex has degree 1 or 3. Two phylogenetic $X$-trees $T$ and $\widetilde T$ are *isomorphic*, written $T \cong \widetilde T$, if some graph isomorphism between them maps each leaf to the leaf with the same label. Let $T$ be a binary phylogenetic $X$-tree with $|X| = n$ leaves. A *binary character* is a map $f \colon X \to \{a, b\}$; an extension of $f$ labels all vertices of $T$ with $a$ or $b$, agreeing with $f$ on the leaves, and the parsimony score $l(f, T)$ is the minimum, over all extensions, of the number of edges whose endpoints get different labels. For an integer $k \ge 1$, the *$A_k$-alignment* of $T$ is

$$A_k(T) = \{f \colon X \to \{a,b\} : l(f, T) = k\},$$

the set of all binary characters requiring exactly $k$ state changes on $T$. $A_k(T)$ *defines* $T$ if $A_k(T) = A_k(\widetilde T)$ forces $T \cong \widetilde T$ for every binary phylogenetic $X$-tree $\widetilde T$.

**Proposition.** Let $k \in \{1, 2\}$. Then $A_k(T)$ defines $T$, that is, $T \cong \widetilde T$ if and only if $A_k(T) = A_k(\widetilde T)$ for every binary phylogenetic $X$-tree $\widetilde T$, and no lower bound on $n$ is needed: for $k \in \{1, 2\}$ it holds for all $n$.

## Sources

- Mirko Wilde and Mareike Fischer, "Defining binary phylogenetic trees using parsimony: New bounds", Discrete Applied Mathematics 341 (2023), 257–269, <https://doi.org/10.1016/j.dam.2023.08.005>; arXiv:2303.03238, Proposition 3 (subsection "Known results"), which the source credits to Corollary 1 of Fischer (2022) and Proposition 1 of Fischer (2019).
