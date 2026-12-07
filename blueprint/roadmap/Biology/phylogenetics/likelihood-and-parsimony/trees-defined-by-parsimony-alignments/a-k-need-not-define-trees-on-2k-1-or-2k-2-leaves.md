# A_k need not define trees on 2k+1 or 2k+2 leaves

This page asks whether two different binary phylogenetic trees with $2k+1$ or $2k+2$ leaves can have the same set of binary characters of parsimony score exactly $k$. The question bounds how far the leaf thresholds of the positive results can drop.

**Setting.** Let $X$ be a set of taxa. A *phylogenetic $X$-tree* is a connected acyclic graph without vertices of degree 2 whose leaves are bijectively labeled by $X$; it is *binary* if every vertex has degree 1 or 3. Two phylogenetic $X$-trees $T$ and $\widetilde T$ are *isomorphic*, written $T \cong \widetilde T$, if some graph isomorphism between them maps each leaf to the leaf with the same label; otherwise they are *non-isomorphic*. A *binary character* is a map $f \colon X \to \{a, b\}$. For a binary phylogenetic $X$-tree $T$, an extension of $f$ labels all vertices of $T$ with $a$ or $b$, agreeing with $f$ on the leaves, and the parsimony score $l(f, T)$ is the minimum, over all extensions, of the number of edges whose endpoints get different labels. For an integer $k \ge 1$, the *$A_k$-alignment* of $T$ is

$$A_k(T) = \{f \colon X \to \{a,b\} : l(f, T) = k\},$$

the set of all binary characters requiring exactly $k$ state changes on $T$.

**Theorem.** For every $k > 2$ there are non-isomorphic binary phylogenetic $X$-trees $T, \widetilde T$ with $|X| \in \{2k+1, 2k+2\}$ and $A_k(T) = A_k(\widetilde T)$.

## Sources

- Mirko Wilde and Mareike Fischer, "Defining binary phylogenetic trees using parsimony: New bounds", Discrete Applied Mathematics 341 (2023), 257–269, <https://doi.org/10.1016/j.dam.2023.08.005>; arXiv:2303.03238, Corollary 3.
