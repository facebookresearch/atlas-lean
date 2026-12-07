# A_k-alignments define binary trees for n ≥ 4k

This page asks how many leaves, relative to $k$, a binary phylogenetic tree must have so that the set of binary characters with parsimony score exactly $k$ on it determines the tree up to isomorphism.

**Setting.** Let $X$ be a set of taxa. A *phylogenetic $X$-tree* is a connected acyclic graph without vertices of degree 2 whose leaves are bijectively labeled by $X$; it is *binary* if every vertex has degree 1 or 3. Two phylogenetic $X$-trees $T$ and $\widetilde T$ are *isomorphic*, written $T \cong \widetilde T$, if some graph isomorphism between them maps each leaf to the leaf with the same label. Let $T$ be a binary phylogenetic $X$-tree with $|X| = n$ leaves. A *binary character* is a map $f \colon X \to \{a, b\}$; an extension of $f$ labels all vertices of $T$ with $a$ or $b$, agreeing with $f$ on the leaves, and the parsimony score $l(f, T)$ is the minimum, over all extensions, of the number of edges whose endpoints get different labels. For an integer $k \ge 1$, the *$A_k$-alignment* of $T$ is

$$A_k(T) = \{f \colon X \to \{a,b\} : l(f, T) = k\},$$

the set of all binary characters requiring exactly $k$ state changes on $T$. $A_k(T)$ *defines* $T$ if $A_k(T) = A_k(\widetilde T)$ forces $T \cong \widetilde T$ for every binary phylogenetic $X$-tree $\widetilde T$.

**Theorem.** For every $k \ge 1$ and $n \ge 4k$, $A_k(T)$ defines $T$: $T \cong \widetilde T$ if and only if $A_k(T) = A_k(\widetilde T)$.

This lowers the previously known threshold $n \ge 20k$.

## Expansion

By Menger's theorem, $l(f, T)$ equals the maximum number of edge-disjoint (equivalently vertex-disjoint) paths in $T$ between the leaves labeled $a$ and those labeled $b$. When $n$ is large relative to $k$, one can route $k$ disjoint leaf-to-leaf paths that avoid any given split, so the characters of score $k$ detect every split of $T$ and hence the tree; a binary tree on $n$ leaves contains $\lfloor n/2 \rfloor$ edge-disjoint leaf-to-leaf paths with any prescribed leaf as an endpoint, which drives the $4k$ bound. The result formalizes the folklore that maximum parsimony recovers the right tree from data with few substitutions per site.

## Sources

- Mirko Wilde and Mareike Fischer, "Defining binary phylogenetic trees using parsimony: New bounds", Discrete Applied Mathematics 341 (2023), 257–269, <https://doi.org/10.1016/j.dam.2023.08.005>; arXiv:2303.03238, Theorem 2.
