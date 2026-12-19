# Sorting the pairwise sums of two lists

Let $A = (a_1, \dots, a_n)$ and $B = (b_1, \dots, b_n)$ be lists of $n$ real numbers. Their *pairwise sums* are the $n^2$ numbers $a_i + b_j$, one for each position $(i, j) \in \{1, \dots, n\}^2$. **Sorting the pairwise sums** means producing a *sorting permutation*: an ordering of the $n^2$ positions along which the sums $a_i + b_j$ are nondecreasing.

When all $n^2$ sums are distinct the sorting permutation is unique. When some sums are equal several orderings qualify, and a unique one is obtained by breaking ties consistently, for example by the lexicographic order of the positions $(i, j)$. The *sumset* $A + B = \{a_i + b_j\}$ of distinct values has fewer than $n^2$ elements exactly when some sums are equal; listing its elements in increasing order forgets which positions, and how many, give each value, so it is a different output from a sorting permutation.

## Depends on

None: the problem is stated from lists of real numbers.

## Sources

- O. Gold and M. Sharir, "Improved Bounds for 3SUM, k-SUM, and Linear Degeneracy", *25th Annual European Symposium on Algorithms* (ESA 2017), LIPIcs 87, Article 42, doi:[10.4230/LIPIcs.ESA.2017.42](https://doi.org/10.4230/LIPIcs.ESA.2017.42), Section 2: "given lists $A = (a_i)_{i\in[n]}$ and $B = (b_i)_{i\in[n]}$ of distinct real numbers, define the pairwise sum $A + B = \{a_i + b_j \mid i, j \in [n]\}$"; "For some of the algorithms presented and reviewed in this paper, it is important to assume that the elements of the pairwise sum are distinct, and therefore have a unique sorting permutation. When numbers do appear multiple times, a unique sorting permutation can be obtained by breaking ties consistently"; their Lemma 4 is stated for "two lists, each of n real numbers", without the distinctness assumption.
- [The Open Problems Project, problem 41](https://topp.openproblem.net/p41), source file `Problems/P.000041` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ("given two sets $X$ and $Y$, our goal is to sort the set $X+Y = \{x+y \mid x \in X, y \in Y\}$").
