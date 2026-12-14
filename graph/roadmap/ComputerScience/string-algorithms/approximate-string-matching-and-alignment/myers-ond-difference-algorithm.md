# Myers's O(ND) difference algorithm

Myers computes a shortest edit script of insertions and deletions, equivalently a longest common subsequence, of two sequences of total length $N$ in $O((D+1)N)$ time, where $D$ is the length of the script, by extending furthest-reaching paths along the diagonals of the edit graph greedily.

**Theorem (Myers, 1986).** Let $A = a_1 \cdots a_M$ and $B = b_1 \cdots b_{M'}$ be sequences over a set whose elements can be compared for equality in constant time, let $N = M + M'$, and let $D$ be the minimum number of single-symbol deletions from $A$ and insertions into $A$ that transform $A$ into $B$, so that $D = N - 2\,\mathrm{lcs}(A, B)$, where $\mathrm{lcs}$ is the length of a longest common subsequence. If $N = 0$ the output is the empty script. Otherwise there is a deterministic algorithm on a random-access machine that computes $D$, a shortest edit script and a longest common subsequence of $A$ and $B$ in $O((D + 1) N)$ time and $O((D + 1) N)$ space; a refinement uses $O(N)$ space within the same time bound. Separately, if the symbols come from a totally ordered set with constant-time comparisons, a variant that first builds a suffix tree of $A$ and $B$ by a comparison-based construction in $O(N \log N)$ time and answers longest-common-extension queries in constant time runs in $O(N \log N + D^{2})$ worst-case time.

## Expansion

In the edit graph on the grid $\{0, \dots, M\} \times \{0, \dots, M'\}$, horizontal and vertical edges (deletions and insertions) cost $1$ and diagonal edges $(i-1, j-1) \to (i, j)$ with $a_i = b_j$ cost $0$; shortest edit scripts are shortest paths from $(0,0)$ to $(M, M')$. Call a path with $e$ non-diagonal edges an $e$-path and index diagonals by $k = i - j$. The key lemma: a furthest-reaching $e$-path on diagonal $k$ is obtained from a furthest-reaching $(e-1)$-path on diagonal $k \pm 1$ by one non-diagonal edge followed by the maximal run ("snake") of diagonal edges. Hence for $e = 0, 1, \dots$ the algorithm stores, for each diagonal $k \in \{-e, -e+2, \dots, e\}$, the furthest row $V_e[k]$ reached, until some $e$-path reaches $(M, M')$; this happens at $e = D$. The total work is $O((N + D) D)$ for the $O(D^2)$ diagonal endpoints and the snakes, which along each of the $D$ rounds cover at most $N$ symbols.

The linear-space refinement runs the greedy search simultaneously from both corners to find the middle snake of an optimal path in $O(ND)$ time and $O(N)$ space, then recurses on the two halves (divide and conquer, as in Hirschberg's method). Replacing snake scans by constant-time longest-common-extension queries on a suffix tree gives the $O(N \log N + D^2)$ variant.

Key unstated prerequisites needed before this node is ready for formalization:

- The edit graph and the correspondence between its shortest paths, shortest insertion–deletion scripts and longest common subsequences, giving $D = N - 2\,\mathrm{lcs}(A,B)$.
- The furthest-reaching $e$-path lemma on diagonal $k$ and the parity constraint $k \equiv e \pmod 2$.
- The middle-snake lemma for the bidirectional search, enabling divide and conquer in linear space.
- Longest-common-extension queries via suffix trees, for the $O(N \log N + D^2)$ variant.

## Depends on

- [Insertion-deletion distance and longest common subsequences](../edit-distance-with-general-costs/indel-distance-lcs-duality.md)

## Proof depends on

- [Insertion-deletion distance and longest common subsequences](../edit-distance-with-general-costs/indel-distance-lcs-duality.md)
- [Longest common subsequence by dynamic programming](../../dynamic-programming/longest-common-subsequence/longest-common-subsequence.md)

## Sources

- E. W. Myers, "An $O(ND)$ difference algorithm and its variations", Algorithmica 1(1–4) (1986), 251–266, [https://doi.org/10.1007/bf01840446](https://doi.org/10.1007/bf01840446) (main theorems: the $O(ND)$ time and space algorithm, its $O(N)$-space refinement and the $O(N \log N + D^2)$ suffix-tree variant, stated in Section 1 and developed in the subsequent sections).
