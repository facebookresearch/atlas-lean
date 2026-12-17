# Landau–Vishkin O(nk) approximate string matching

Landau and Vishkin find all occurrences of a pattern in a text with at most $k$ differences (mismatches, insertions or deletions) in $O(kn)$ time over a fixed alphabet, by extending diagonals of the dynamic-programming table with constant-time longest-common-extension queries.

**Theorem (Landau and Vishkin, 1989).** Fix a finite alphabet $\Sigma$. Let $P \in \Sigma^m$ be a pattern and $T \in \Sigma^n$ a text with $1 \le m \le n$, and let $k$ be an integer with $1 \le k \le m$. For each position $j \in \{1, \dots, n\}$ say that $P$ *occurs ending at $j$ with at most $k$ differences* if there is $i$ with $1 \le i \le j + 1$ such that the edit distance (unit-cost insertions, deletions and substitutions) between $P$ and $T[i..j]$ is at most $k$, where $T[j+1..j]$ is the empty string (so when $k = m$ every $j \in \{1, \dots, n\}$ is reported; the end position $0$ is not considered). There is a deterministic algorithm on a random-access machine with words of $\Theta(\log n)$ bits that outputs all such positions $j$ in

$$
O(k n)
$$

worst-case time, the constant depending on $|\Sigma|$ only.

## Expansion

Let $D(i, j)$, for $0 \le i \le m$ and $0 \le j \le n$, be the minimum edit distance between $P[1..i]$ and a substring of $T$ ending at $j$ (possibly empty), so $D(0, j) = 0$, $D(i, 0) = i$, and the occurrences are the $j \ge 1$ with $D(m, j) \le k$. Values along each diagonal $d = j - i$ are nondecreasing and increase by at most one at a time, so for $0 \le e \le k$ define $L_{d, e}$ as the largest row $i \le \min(m, n - d)$ with $i \ge \max(0, -d)$ and $D(i, i + d) \le e$, and $L_{d, e} = -\infty$ if there is none. Only diagonals $-k \le d \le n$ are needed. Initial conditions: $L_{d, -1} = -1$ for $0 \le d \le n$ (free start in the text) and $L_{d, -d-1} = -d - 1$ for $-k \le d < 0$ (the entry $D(-d, 0) = -d$ in column $0$), with $L_{d, e} = -\infty$ for $e < -d - 1$ and for diagonals outside the range. Recurrence for $e \ge \max(0, -d)$: let $i_0 = \max(L_{d, e-1} + 1,\ L_{d-1, e-1},\ L_{d+1, e-1} + 1)$ (substitution, insertion, deletion), clipped to $\min(m, n - d)$; then slide: $L_{d, e}$ is the largest $i \ge i_0$ with $i \le \min(m, n - d)$ such that $P[i_0 + 1..i] = T[i_0 + d + 1..i + d]$. The slide reads $P$ and $T$ only at positions inside the strings, and it is one longest-common-extension query between a suffix of $P$ and a suffix of $T$, capped by the remaining lengths. Position $j \ge 1$ is reported when $L_{j - m, e} = m$ for some $e \le k$.

Build the suffix tree of the string $P \# T$, with a separator letter $\#$ outside $\Sigma$, in $O(n + m)$ time (fixed alphabet) and preprocess it for constant-time lowest common ancestor queries; the string depth of the LCA of two leaves is their longest common extension. Each of the $O(kn)$ values $L_{d, e}$ then costs $O(1)$.

Key unstated prerequisites needed before this node is ready for formalization:

- The approximate-matching dynamic program $D(i, j)$ with free start in the text, its boundary values, and the diagonal monotonicity property $D(i+1, j+1) \in \{D(i, j), D(i, j) + 1\}$.
- The diagonal recurrence for $L_{d,e}$ with the stated initial conditions and clipping, and its equivalence to the dynamic program.
- Linear-time suffix tree construction for a constant-size alphabet.
- Constant-time lowest common ancestor queries after linear preprocessing, giving longest-common-extension queries in $O(1)$.

## Depends on

- [Edit distance algorithm](../edit-distance/edit-distance.md)

## Proof depends on

- [Edit distance algorithm](../edit-distance/edit-distance.md)
- [Suffix trees in linear time through suffix arrays](../../data-structures/tries-and-integer-dictionaries/suffix-tree/linear-time-suffix-tree-construction.md)
- [Constant-time lowest common ancestor queries after linear preprocessing](../../data-structures/range-query-and-spatial-structures/advanced-data-structures/linear-preprocessing-lowest-common-ancestor.md)

## Sources

- G. M. Landau and U. Vishkin, "Fast parallel and serial approximate string matching", Journal of Algorithms 10(2) (1989), 157–169, [https://doi.org/10.1016/0196-6774(89)90010-2](https://doi.org/10.1016/0196-6774(89)90010-2) (main serial theorem, all occurrences with at most $k$ differences in $O(kn)$ time for a fixed alphabet, stated in Section 1 with the diagonal recurrence in the serial algorithm section).
