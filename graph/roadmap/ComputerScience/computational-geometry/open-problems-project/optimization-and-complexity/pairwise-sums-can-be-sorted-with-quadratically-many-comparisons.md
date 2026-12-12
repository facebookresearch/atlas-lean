# Pairwise sums can be sorted with quadratically many comparisons

For lists $A$ and $B$ of $n$ real numbers each, [their $n^2$ pairwise sums can be sorted](sorting-the-pairwise-sums-of-two-lists.md) with at most $2n^2 + 8n \log_2 n + O(1)$ pairwise comparisons between sums. The bound counts comparisons only: it does not bound the time needed to choose which comparisons to make.

## Depends on

- [Sorting the pairwise sums of two lists](sorting-the-pairwise-sums-of-two-lists.md)
- [Comparison trees](../../../sorting-and-searching/algorithm-analysis-models/comparison-trees.md)

## Proof depends on

The two results the proof uses are not yet stated; see the Expansion.

## Expansion

This page becomes ready once:

- Proof prerequisite: a list of $m$ numbers whose sorted order is one of $\Pi$ possible orders can be sorted with $2m + \log_2 \Pi$ comparisons (Fredman 1976; Gold and Sharir, Lemma 3), which is not yet stated.
- Proof prerequisite: the sorted order of the pairwise sums of two lists of $n$ real numbers is one of $O(n^{8n})$ possible orders, from the bound on the number of regions of an arrangement of hyperplanes (Gold and Sharir, Section 2), which is not yet stated.

## Sources

- O. Gold and M. Sharir, "Improved Bounds for 3SUM, k-SUM, and Linear Degeneracy", *25th Annual European Symposium on Algorithms* (ESA 2017), LIPIcs 87, Article 42, doi:[10.4230/LIPIcs.ESA.2017.42](https://doi.org/10.4230/LIPIcs.ESA.2017.42), Section 2: Lemma 3 (Fredman 1976), "A list L of n numbers, whose sorted order is one of Π possible permutations, can be sorted with 2n + log Π pairwise comparisons"; the count "the number of possible sorting permutations of A + B is … O(n^{8n})"; and Lemma 4, by which "(A + B)|F can be sorted with at most 2|F| + 4n log |F| + O(1) comparisons" for a set $F$ of positions, applied to all $n^2$ positions as the paper notes: "In Lemma 4, the case F = [n]² goes back to Fredman [18], who showed that O(n²) comparisons suffice to sort A + B."
- M. L. Fredman, "How good is the information theory bound in sorting?", *Theoretical Computer Science* 1 (1976), 355–361, doi:[10.1016/0304-3975(76)90078-5](https://doi.org/10.1016/0304-3975%2876%2990078-5).
- [The Open Problems Project, problem 41](https://topp.openproblem.net/p41), source file `Problems/P.000041` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Partial and Related Results (Fredman "proved that if a given partial order on $m$ elements has $L$ linear extensions, then the set can be sorted in at most $\log_2 L + 2m$ comparisons", and "Fredman's algorithm can sort $X+Y$ using only $8n\log n + 2n^2$ comparisons; unfortunately, the algorithm needs exponential time to choose which comparisons to perform!").
