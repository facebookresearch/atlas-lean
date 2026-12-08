# Sorting a sumset

**Question as posed (TOPP 41).** Given two sets $X$ and $Y$ of $n$ real numbers each, how quickly can the set $X+Y=\{x+y : x\in X,\ y\in Y\}$ be sorted? Sorting it as $n^2$ unrelated numbers takes $O(n^2\log n)$ time, and TOPP asks whether the logarithmic factor can be removed: can $X+Y$ be sorted in $O(n^2)$ running time on the real RAM?

**Comparison bound.** Fredman proved that a list of $m$ numbers whose sorted order is one of $\Pi$ possible orders can be sorted with $\log_2\Pi+2m$ comparisons. The sorted order of $X+Y$ is one of $O(n^{8n})$ possible orders, so $8n\log_2 n+2n^2+O(1)$ comparisons suffice. This bound counts comparisons only, not the time needed to choose them.

## Depends on

- [Comparison trees](../../../../algorithmic-models-and-classical-problems/distribution-sorting-and-searching/algorithm-analysis-models/comparison-trees.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Keep the number of comparisons apart from the total running time, and the order of the output apart from the set of distinct values when sums tie.

## Sources

- [The Open Problems Project, problem 41](https://topp.openproblem.net/p41).
- [How good is the information theory bound in sorting?](https://doi.org/10.1016/0304-3975%2876%2990078-5).
- [Improved Bounds for 3SUM, k-SUM, and Linear Degeneracy](https://doi.org/10.4230/LIPIcs.ESA.2017.42), Lemma 3 and the count of sorted orders of $A+B$ that follows it.
