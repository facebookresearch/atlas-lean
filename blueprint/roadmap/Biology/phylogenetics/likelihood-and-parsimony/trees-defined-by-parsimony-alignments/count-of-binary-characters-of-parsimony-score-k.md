# Count of binary characters of parsimony score k

This page counts the binary characters that have a given parsimony score $k$ on a fixed binary phylogenetic tree. It asks whether that number depends on the shape of the tree or only on its number of leaves.

**Setting.** Let $T$ be a binary phylogenetic $X$-tree with $|X| = n$ leaves. That is, $T$ is a connected acyclic graph whose leaves are bijectively labeled by $X = \{1, \ldots, n\}$ and whose inner vertices all have degree 3. A binary character is a map $f: X \to \{a, b\}$, normalized by $f(1) = a$ so that $f$ and its state-swapped copy are identified. Binary characters then correspond to $X$-splits, the bipartitions of $X$ into two non-empty parts. Removing an edge of $T$ induces one such split. An extension $g$ of $f$ assigns states to all vertices of $T$ and agrees with $f$ on $X$. Its changing number $ch(g)$ is the number of edges whose endpoints get different states. The parsimony score is $l(f, T) = \min_g ch(g)$, the minimum over all extensions $g$ of $f$. Let $A_k(T)$ be the set of binary characters with $l(f, T) = k$, the *alignment induced by $T$ and $k$*. $\binom{m}{j}$ denotes the binomial coefficient.

**Theorem (Steel).** For $k \ge 1$ with $2k \le n$,
$$|A_k(T)| = \frac{2n - 3k}{k}\binom{n - k - 1}{k - 1}\,2^{k-1}.$$
In particular $|A_k(T)|$ depends only on $n$ and $k$, not on the shape of $T$; for $k = 1$ it equals $2n - 3$, the number of edges (splits) of $T$.

## Proof sketch

A character with score $k$ has optimal extensions that change state on exactly $k$ edges, but one character can have several such edge sets, so characters are not counted by edge sets. Rooting $T$ by subdividing an edge does not change scores, and Steel counts the score-$k$ characters on the rooted tree by their Fitch root-state set: $\binom{n-k-1}{k}2^k$ with root set $\{a\}$, as many with $\{b\}$, and $\binom{n-k-1}{k-1}2^k$ with $\{a,b\}$. Halving the total for the state swap gives $2^{k-1}\big(2\binom{n-k-1}{k} + \binom{n-k-1}{k-1}\big) = \frac{2n-3k}{k}\binom{n-k-1}{k-1}2^{k-1}$, which depends only on $n$ and $k$. As a check, for $n = 6$ the formula gives $9$, $18$ and $4$ characters of scores $1, 2, 3$, which together with the constant character account for all $2^5 = 32$ normalized binary characters.

## Sources

- Mareike Fischer, "Defining Binary Phylogenetic Trees Using Parsimony", *Annals of Combinatorics* 27 (2023), 457–467, <https://doi.org/10.1007/s00026-022-00627-x>. Preprint version: arXiv:2111.04385 (2021), Section 2.2, Theorem 1 (quoting M. Steel, *Phylogeny: Discrete and Random Processes in Evolution*, SIAM 2016), <https://doi.org/10.48550/arXiv.2111.04385>.
