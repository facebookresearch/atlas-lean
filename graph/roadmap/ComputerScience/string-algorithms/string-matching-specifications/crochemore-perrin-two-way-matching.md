# Crochemore–Perrin two-way string matching

Crochemore and Perrin's two-way string matching algorithm splits the pattern at a critical factorization, scans the right part left to right and the left part right to left, and finds all occurrences in linear time using only a constant number of extra memory cells.

**Theorem (Crochemore and Perrin, 1991).** Let $\Sigma$ be a linearly ordered alphabet whose letters can be compared in constant time, let $x \in \Sigma^m$ be a pattern with $m \ge 1$ and $y \in \Sigma^n$ a text. There is a deterministic algorithm that reports all positions $i$ with $y[i+1..i+m] = x$, each as soon as it is found (the output is streamed and not stored), performs $O(m + n)$ letter comparisons and other elementary operations, and uses, besides read-only access to $x$ and $y$, only a constant number of memory cells each holding an integer of absolute value at most $m + n$. Its preprocessing computes a critical factorization $x = uv$ with $|u| < p(x)$, where $p(x)$ is the smallest period of $x$ and $u$ may be empty: it computes the lexicographically maximal suffix of $x$ for the given order and for the reverse order, together with the period of each, and takes $v$ to be the shorter of the two suffixes (the one with the larger starting index).

## Expansion

For a factorization $x = uv$ with $v$ nonempty, the local period is the smallest $r \ge 1$ for which some word $w$ of length $r$ satisfies both: $w$ is a suffix of $u$ or $u$ is a suffix of $w$; and $w$ is a prefix of $v$ or $v$ is a prefix of $w$ (with $u$ empty, the first condition always holds). It is at most $p(x)$, and the factorization is critical when it equals $p(x)$. The Critical Factorization Theorem guarantees a critical factorization with $|u| < p(x)$, and Crochemore and Perrin show that splitting before the later-starting of the two maximal suffixes gives one. The maximal-suffix computation, in linear time and constant space, also returns the period $q$ of the selected maximal suffix $v$; this $q$, not the global period $p(x)$, is what the search uses. For example, for $x = aa$ both maximal suffixes are $x$ itself, so $u$ is empty, $v = x$ and $q = 1$.

Write $\ell = |u|$ and index $x$ from $0$. *Periodicity test:* the pattern is treated as periodic when $\ell + q \le m$ and $x[0..\ell) = x[q..q + \ell)$, that is, when the period $q$ of $v$ extends to the left over all of $u$; in that case $q = p(x)$ (with $\ell = 0$ the test always succeeds). *Periodic search*, with window start $j$ and a remembered prefix length $\mathit{mem}$, both initially $0$: compare $x[i]$ with $y[j+i]$ for $i$ from $\max(\ell, \mathit{mem})$ upward; on a mismatch at $i < m$ set $j \leftarrow j + i - \ell + 1$ and $\mathit{mem} \leftarrow 0$. Otherwise compare $x[i]$ with $y[j+i]$ for $i$ from $\ell - 1$ down to $\mathit{mem}$; if all match, report $j$; in either case then set $j \leftarrow j + q$ and $\mathit{mem} \leftarrow m - q$. *Nonperiodic search*, used when the test fails: let $q' = \max(\ell, m - \ell) + 1$; scan the right part as before from $i = \ell$, on a mismatch at $i$ shift by $i - \ell + 1$, and otherwise scan the left part from $\ell - 1$ down to $0$, report on success, and shift by $q'$, with no remembered prefix. An empty left part means that the right-to-left scan is empty. Criticality guarantees that no shift skips an occurrence, and each text position is compared $O(1)$ times amortized.

Key unstated prerequisites needed before this node is ready for formalization:

- Periods of words, the smallest period $p(x)$, and borders.
- Local periods defined by compatible partial overlaps, including an empty left factor, and the Critical Factorization Theorem.
- The maximal-suffix lemma: the later-starting of the maximal suffixes for an order and its reverse yields a critical factorization; maximal suffixes with their periods in linear time and constant space.
- The periodicity test using the period of the selected maximal suffix, and correctness of the periodic and nonperiodic shift rules with the remembered prefix, with the amortized bound on comparisons.

## Depends on

- [Borders and periods of words](../palindromes-lcp-arrays-and-multipattern-matching/borders-and-periods.md)

## Proof depends on

- [Borders and periods of words](../palindromes-lcp-arrays-and-multipattern-matching/borders-and-periods.md)

## Sources

- M. Crochemore and D. Perrin, "Two-way string-matching", Journal of the ACM 38(3) (1991), 650–674, [https://doi.org/10.1145/116825.116845](https://doi.org/10.1145/116825.116845) (main theorem, the linear-time constant-space two-way algorithm, stated in Section 1; the critical factorization from maximal suffixes with their periods and the periodic and nonperiodic search procedures in the body).
