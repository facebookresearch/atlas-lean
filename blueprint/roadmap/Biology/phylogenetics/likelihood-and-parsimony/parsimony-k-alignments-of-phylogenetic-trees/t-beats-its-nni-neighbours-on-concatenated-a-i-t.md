# T beats its NNI neighbours on concatenated A_i(T)

This page concerns alignments built from copies of the alignments of binary characters that need exactly $i$ substitutions on a binary phylogenetic tree $T$, for $i = 0, \dots, k$. It asks how their parsimony score on $T$ compares with their score on a tree one NNI move away.

**Setting.** Let $T$ be a binary phylogenetic $X$-tree with $|X| = n$. For a binary character $f : X \to \{a, b\}$, $l(f, T)$ is its parsimony score (minimum number of substitutions on $T$, computed by Fitch's algorithm), and for an alignment $A$, $l(A, T) = \sum_{f \in A} l(f, T)$. For $i \ge 0$, the $A_i$-alignment $A_i(T)$ consists of all binary characters $f$ with $l(f, T) = i$ (each character counted once, up to swapping $a$ and $b$). Alignments are multisets of characters, and a concatenation of alignments is the union of these multisets. A concatenation of copies of $A_0(T), \dots, A_k(T)$ contains each $A_i(T)$ some number $m_i \ge 0$ of times. Two binary trees are NNI neighbours if one arises from the other by swapping two subtrees across an inner edge.

**Theorem.** Let $k$ be a natural number, let $T$ be a binary phylogenetic $X$-tree with $|X| = n$ and let $T'$ be an NNI neighbour of $T$; if $n > 9k - 11 + \sqrt{9k^2 - 22k + 17}$, then any concatenation $A$ of copies of $A_0(T), \dots, A_k(T)$ satisfies $l(A, T) \le l(A, T')$, strictly if some $A_i(T)$ with $i > 0$ is included.

## Sources

- Mareike Fischer, "On the Correctness of Maximum Parsimony for Data with Few Substitutions in the NNI Neighborhood of Phylogenetic Trees", *Annals of Combinatorics* 29 (2025), 615–635, <https://doi.org/10.1007/s00026-024-00725-y>. Preprint version: arXiv:2403.01282 (2024), Corollary 2, <https://doi.org/10.48550/arXiv.2403.01282>.
