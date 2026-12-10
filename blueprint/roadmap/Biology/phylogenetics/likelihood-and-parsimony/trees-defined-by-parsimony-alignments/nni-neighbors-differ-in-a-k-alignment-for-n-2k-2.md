# NNI neighbors differ in A_k-alignment for n > 2k+2

This page compares a binary phylogenetic tree with the trees one nearest neighbor interchange away. It asks, in terms of $k$ and the number of leaves, whether such a neighbor can have the same set of characters of parsimony score exactly $k$.

**Setting.** Let $X$ be a set of taxa. A *phylogenetic $X$-tree* is a connected acyclic graph without vertices of degree 2 whose leaves are bijectively labeled by $X$; it is *binary* if every vertex has degree 1 or 3. Two phylogenetic $X$-trees $T$ and $\widetilde T$ are *isomorphic*, written $T \cong \widetilde T$, if some graph isomorphism between them maps each leaf to the leaf with the same label. Let $T$ be a binary phylogenetic $X$-tree with $|X| = n$ leaves. A *binary character* is a map $f \colon X \to \{a, b\}$; an extension of $f$ labels all vertices of $T$ with $a$ or $b$, agreeing with $f$ on the leaves, and the parsimony score $l(f, T)$ is the minimum, over all extensions, of the number of edges whose endpoints get different labels. For an integer $k \ge 1$, the *$A_k$-alignment* of $T$ is

$$A_k(T) = \{f \colon X \to \{a,b\} : l(f, T) = k\},$$

the set of all binary characters requiring exactly $k$ state changes on $T$. A *nearest neighbor interchange* (NNI) takes an inner edge $e$ of $T$, deletes the four edges adjacent to $e$, and swaps two of the four resulting subtrees so that the new tree is not isomorphic to $T$.

**Theorem.** For $k \ge 1$ and $n > 2k + 2$, if $\widetilde T$ is obtained from $T$ by one nearest neighbor interchange, then $A_k(T) = A_k(\widetilde T)$ only if $T \cong \widetilde T$.

## Expansion

For NNI neighbors a cherry-reduction induction compares the alignments directly.

## Sources

- Mirko Wilde and Mareike Fischer, "Defining binary phylogenetic trees using parsimony: New bounds", Discrete Applied Mathematics 341 (2023), 257–269, <https://doi.org/10.1016/j.dam.2023.08.005>; arXiv:2303.03238, Theorem 3.
