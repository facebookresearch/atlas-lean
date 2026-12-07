# Size of the A_k-alignment of a binary tree

This page counts the binary characters that have parsimony score exactly $k$ on an unrooted binary phylogenetic tree with $n$ leaves. It also asks how this number depends on the shape of the tree.

**Definitions.** Let $X$ be a finite taxon set with $|X| = n$. Let $T$ be an unrooted binary phylogenetic $X$-tree, that is, a tree with no vertex of degree 2 and with maximum degree 3, whose leaves are bijectively labelled by $X$. A *binary character* is a map $f: X \to \{a,b\}$. An *extension* of $f$ on $T$ is a map $g$ from the vertices of $T$ to $\{a,b\}$ that agrees with $f$ on $X$. Its *changing number* is the number of edges $\{v,w\}$ of $T$ with $g(v) \ne g(w)$. The Fitch parsimony score $l(f,T)$ of $f$ on $T$ is the minimum changing number over all extensions of $f$ on $T$. For an integer $k \ge 1$ the *$A_k$-alignment* of $T$ is

$$A_k(T) = \{ f : X \to \{a,b\} \ :\ l(f,T) = k \}.$$

Here $\binom{m}{j}$ is the binomial coefficient, and it is $0$ when $j > m$.

**Theorem.** Let $k \ge 1$ and let $T$ be an unrooted binary phylogenetic $X$-tree with $|X| = n$. Then

$$|A_k(T)| = \frac{2n-3k}{k}\binom{n-k-1}{k-1}\, 2^k ,$$

independent of the shape of $T$. In particular $A_k(T) = \emptyset$ whenever $n < 2k$.

## Expansion

Since $|A_k(T)|$ does not depend on $T$, the sizes alone never distinguish trees. The question is purely about which characters occur.

## Sources

- Mirko Wilde and Mareike Fischer, "A Complete Characterization of Pairs of Binary Phylogenetic Trees with Identical $A_k$-Alignments", Annals of Combinatorics (2026), <https://doi.org/10.1007/s00026-026-00848-4>; arXiv:2408.07011, Theorem 3.
