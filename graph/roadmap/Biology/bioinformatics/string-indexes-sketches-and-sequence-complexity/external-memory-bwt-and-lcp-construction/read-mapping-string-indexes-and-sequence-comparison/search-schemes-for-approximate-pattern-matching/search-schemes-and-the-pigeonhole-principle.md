# Search schemes and the pigeonhole principle

**Setting.** A pattern $P$ to be matched against a text with at most $k$ errors, indexed by a bidirectional FM index, is partitioned into $p$ parts, numbered $1, \dots, p$; $p$ and $k$ are natural numbers.

**Search schemes.** A *search* is a triple $\mathcal{S} = (\pi, L, U)$ of arrays of length $p$, where $\pi$ is a permutation of $\{1,\dots,p\}$, the order in which the parts are matched, with the *connectivity property* (for every $i$, the parts $\pi[1],\dots,\pi[i]$ form a contiguous block of part indices, so the match grows only to the left or right), and $L$ and $U$ are arrays of natural numbers with $L[i] \le U[i]$ for every $i$ and $L, U$ non-decreasing; $L[i]$ and $U[i]$ are lower and upper bounds on the cumulative number of errors after the parts $\pi[1],\dots,\pi[i]$ have been matched. The search *accepts* a distribution of errors over the parts, with $e_j$ errors in part $j$, when $L[i] \le e_{\pi[1]} + \cdots + e_{\pi[i]} \le U[i]$ for every $i$. A set of searches is a *search scheme* for $k$ errors when every distribution with $e_1 + \cdots + e_p \le k$ is accepted by at least one of its searches.

## Remarks

The [pigeonhole principle](../../pigeonhole-principle.md) page states that, for a pattern split into $k + 1$ parts, every occurrence with at most $k$ errors matches at least one part exactly; the [pigeonhole search](../../../../search-schemes-for-approximate-pattern-matching/pigeonhole-search-accepts-iff.md) starting at part $i$ accepts an error vector exactly when part $i$ has no error and the total is at most $k$. A search scheme is [lossless](../../lossless.md): it finds every occurrence of the pattern with at most $k$ errors, for Hamming and for edit distance. The three searches $(123, 000, 022)$, $(321, 000, 012)$ and $(213, 001, 012)$ [form a search scheme](../../is-search-scheme-example-scheme.md) for $k = 2$ errors over $p = 3$ parts.

## Sources

- L. Renders, K. Marchal, J. Fostier, "Dynamic partitioning of search patterns for approximate pattern matching using search schemes", iScience 24(7) (2021) 102687, Introduction and Background on search schemes (after Kucherov, Salikhov and Tsur), <https://doi.org/10.1016/j.isci.2021.102687>, PMCID PMC8246400.
