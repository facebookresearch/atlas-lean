# T beats its NNI neighbours on A_k(T) for small k

This page asks whether maximum parsimony prefers a binary phylogenetic tree $T$ to every tree one nearest-neighbour-interchange (NNI) move away. The data is the alignment of all binary characters that need exactly $k$ substitutions on $T$, with $k$ small relative to the number of leaves.

**Setting.** Let $T$ be a binary phylogenetic $X$-tree with $|X| = n$. For a binary character $f : X \to \{a, b\}$, $l(f, T)$ is its parsimony score (minimum number of substitutions on $T$, computed by Fitch's algorithm), and for an alignment $A$, $l(A, T) = \sum_{f \in A} l(f, T)$. The $A_k$-alignment $A_k(T)$ consists of all binary characters $f$ with $l(f, T) = k$ (each character counted once, up to swapping $a$ and $b$). Two binary trees are NNI neighbours if one arises from the other by swapping two subtrees across an inner edge. The NNI neighbourhood of $T$ consists of $T$ together with all its NNI neighbours. A maximum parsimony tree for an alignment $A$ within this neighbourhood is a tree of the neighbourhood that minimises $l(A, \cdot)$ there.

**Theorem.** Let $T, T'$ be NNI neighbours on $X$ with $|X| = n$, and let $k$ be a natural number with

$$0 < k < \frac{n}{8} + \frac{11}{9} - \frac{1}{18}\sqrt{9\Big(\frac{n}{4}\Big)^2 + 16}.$$

Then $l(A_k(T), T) < l(A_k(T), T')$: $T$ is the unique maximum parsimony tree for $A_k(T)$ within its NNI neighbourhood. The bound is asymptotically $k < n/12 + O(1)$.

## Proof sketch

Fitch's algorithm roots the tree and assigns each leaf $x$ the set $\{f(x)\}$. It assigns each inner vertex whose children carry sets $A, B$ the set $A \cap B$ if this is nonempty and $A \cup B$ otherwise. Then $l(f, T)$ is the number of unions taken, and the set assigned to the root is the Fitch root-state set.

An NNI move across the inner edge $e$ separating subtrees $T_1, T_2$ from $T_3, T_4$ changes a character's score only if the score on $e$ differs, by exactly one, between $T$ and $T'$. This forces conditions on the Fitch root-state sets of the four subtrees.

Next, count the characters with prescribed score and root-state set on a rooted binary tree $T$ with $n$ leaves. Write $N_{\{a\}}(T,k)$ and $N_{\{a,b\}}(T,k)$ for the numbers of characters of score $k$ whose root-state set is $\{a\}$, respectively $\{a,b\}$. Then $N_{\{a\}}(T,k) = \binom{n-k-1}{k}2^k$ and $N_{\{a,b\}}(T,k) = \binom{n-k-1}{k-1}2^k$ (Steel). Comparing the characters that favour $T$ with those that favour $T'$ gives a quadratic inequality in $k$ whose root is the stated bound.

## Sources

- Mareike Fischer, "On the Correctness of Maximum Parsimony for Data with Few Substitutions in the NNI Neighborhood of Phylogenetic Trees", *Annals of Combinatorics* 29 (2025), 615–635, <https://doi.org/10.1007/s00026-024-00725-y>. Preprint version: arXiv:2403.01282 (2024), Theorem 3 and Observation 1, <https://doi.org/10.48550/arXiv.2403.01282>.
