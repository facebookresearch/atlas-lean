# T is the unique MP tree of A_2(T) when n ≥ 9

This page asks whether maximum parsimony (MP) singles out a binary phylogenetic tree $T$ among all binary phylogenetic trees on the same leaves. The data is the alignment of all binary characters that need exactly two substitutions on $T$, and the tree has at least nine leaves.

**Setting.** A phylogenetic $X$-tree is a tree whose leaves are bijectively labelled by the set $X$; it is binary if every inner vertex has degree 3. Let $T$ be a binary phylogenetic $X$-tree with $|X| = n$. For a binary character $f : X \to \{a, b\}$, $l(f, T)$ is its parsimony score (minimum number of substitutions on $T$, computed by Fitch's algorithm), and for an alignment $A$, $l(A, T) = \sum_{f \in A} l(f, T)$. The $A_k$-alignment $A_k(T)$ consists of all binary characters $f$ with $l(f, T) = k$ (each character counted once, up to swapping $a$ and $b$). A maximum parsimony tree for an alignment $A$ is a binary phylogenetic $X$-tree minimising $l(A, \cdot)$ among all binary phylogenetic $X$-trees. Such a tree $T$ is the unique one if $l(A, T) < l(A, T')$ for every binary phylogenetic $X$-tree $T' \ne T$.

**Theorem.** Let $T$ be a binary phylogenetic $X$-tree with $|X| = n$. Then, for $k = 2$ when $n \ge 9$, $T$ is the unique maximum parsimony tree over all trees for $A_2(T)$, that is, $l(A_2(T), T) < l(A_2(T), T')$ for every binary phylogenetic $X$-tree $T' \ne T$.

## Sources

- Mareike Fischer, "On the Correctness of Maximum Parsimony for Data with Few Substitutions in the NNI Neighborhood of Phylogenetic Trees", *Annals of Combinatorics* 29 (2025), 615–635, <https://doi.org/10.1007/s00026-024-00725-y>. Preprint version: arXiv:2403.01282 (2024), Theorem 1 (second assertion), <https://doi.org/10.48550/arXiv.2403.01282>.
