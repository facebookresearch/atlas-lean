# A_k-alignments determine binary trees for n ≥ 2k+3

This page asks when the set of all binary characters with parsimony score $k$ on an unrooted binary phylogenetic tree is enough to recover that tree. It treats trees whose number of leaves is large compared with $k$.

**Definitions.** Let $X$ be a finite taxon set with $|X| = n$. Let $T$ be an unrooted binary phylogenetic $X$-tree, that is, a tree with no vertex of degree 2 and with maximum degree 3, whose leaves are bijectively labelled by $X$. A *binary character* is a map $f: X \to \{a,b\}$. An *extension* of $f$ on $T$ is a map $g$ from the vertices of $T$ to $\{a,b\}$ that agrees with $f$ on $X$. Its *changing number* is the number of edges $\{v,w\}$ of $T$ with $g(v) \ne g(w)$. The Fitch parsimony score $l(f,T)$ of $f$ on $T$ is the minimum changing number over all extensions of $f$ on $T$. For an integer $k \ge 1$ the *$A_k$-alignment* of $T$ is

$$A_k(T) = \{ f : X \to \{a,b\} \ :\ l(f,T) = k \}.$$

For binary phylogenetic $X$-trees $T$ and $\widetilde T$, $T \cong \widetilde T$ means that $T$ and $\widetilde T$ are isomorphic as phylogenetic $X$-trees. That is, there is a graph isomorphism between them that maps each leaf to the leaf with the same label.

**Theorem.** Let $k \ge 1$ and let $T, \widetilde T$ be binary phylogenetic $X$-trees with $n \ge 2k+3$. Then $T \cong \widetilde T$ if and only if $A_k(T) = A_k(\widetilde T)$.

## Expansion

When $n \ge 2k+3$, the inequality of the criterion in [NNI neighbours with identical A_k-alignments](nni-neighbours-with-identical-a-k-alignments.md) fails for every NNI neighbour. A cherry-reduction induction then extends the uniqueness from NNI neighbours to all pairs, because a shared cherry reduces the question to $A_k$ and $A_{k-1}$ on smaller trees. For every $k \ge 3$ the bound $2k+3$ is sharp: for $n = 2k+2$ there are distinct trees with equal $A_k$-alignments.

## Sources

- Mirko Wilde and Mareike Fischer, "A Complete Characterization of Pairs of Binary Phylogenetic Trees with Identical $A_k$-Alignments", Annals of Combinatorics (2026), <https://doi.org/10.1007/s00026-026-00848-4>; arXiv:2408.07011, Theorem 5.
