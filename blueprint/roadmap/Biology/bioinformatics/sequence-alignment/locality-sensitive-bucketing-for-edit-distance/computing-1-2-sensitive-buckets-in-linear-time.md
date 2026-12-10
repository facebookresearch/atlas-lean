# Computing (1, 2)-sensitive buckets in linear time

This page asks how fast the buckets of one sequence can be found under the optimal (1, 2)-sensitive bucketing function on length-$n$ sequences. The aim is to avoid building the function on all of $\Sigma^n$, so that it can be applied to a small set of sequences, such as the $n$-mers of a genome.

**Setting.** Fix an alphabet $\Sigma$ with $|\Sigma| > 1$ and $n \ge 1$, and let $S_n = \Sigma^n$ with the Levenshtein (edit) distance $\operatorname{edit}$. For a set $B$ of buckets, a bucketing function is a map $f : S_n \to \mathcal{P}(B)$, where $\mathcal{P}(B)$ is the power set of $B$. So $f(s)$ is the set of buckets that hold $s$. Order $\Sigma = \{\sigma_1 < \dots < \sigma_{|\Sigma|}\}$, and order $S_n$ lexicographically by this order. Let $f$ be the bucketing function built as follows. Scan the sequences of $S_n$ in lexicographic order. For each occurrence of the smallest letter $\sigma_1$ at a position $i$ of a sequence $r$, open a new bucket, numbered by the next integer $1, 2, \dots$. This bucket contains the $|\Sigma|$ sequences obtained from $r$ by substituting any letter at position $i$. Each $s \in S_n$ lies in $n$ buckets, one per position, as shown in [Tight bounds for (1, 2)-sensitive bucketing](tight-bounds-for-1-2-sensitive-bucketing.md). For a subset $X \subseteq S_n$, the restriction of $f$ to $X$ is the map $X \to \mathcal{P}(B)$, $s \mapsto f(s)$, and $|X|$ is the number of sequences in $X$. Each arithmetic operation is counted as taking constant time.

**Theorem.** For the bucketing function $f$ above, the $n$ buckets of any given $s$ can be computed directly in $O(n)$ arithmetic operations, so the restriction of $f$ to any subset $X \subseteq S_n$ (for example the $n$-mers of a genome) is computable in $O(n|X|)$ time.

## Expansion

*Direct computation.* The bucket index opened at position $i$ of $r$ equals one plus the number of $\sigma_1$ occurrences in sequences lexicographically before $r$, plus those before position $i$ in $r$; that count satisfies a recursion over prefixes that evaluates in linear time.

## Sources

- K. Chen, M. Shao, "Locality-sensitive bucketing functions for the edit distance", Algorithms for Molecular Biology 18 (2023) 7, Section "An optimal (1, 2)-sensitive bucketing function" (text and pseudocode after Theorem 1), <https://doi.org/10.1186/s13015-023-00234-2>, PMCID PMC10367278.
