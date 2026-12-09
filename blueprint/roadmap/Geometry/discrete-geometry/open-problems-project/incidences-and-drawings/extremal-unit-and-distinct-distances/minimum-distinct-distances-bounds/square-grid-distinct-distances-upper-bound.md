# A square grid bounds the minimum planar distance count from above

There is an absolute constant $C>0$ such that, for every sufficiently large integer $n$, some set of $n$ distinct points in the Euclidean plane determines at most $C n/\sqrt{\log n}$ distinct distances. This upper bound counts zero.

## Depends on

- [Minimum number of distinct distances](../../../../part-01/distinct-and-unit-distances/minimal-distinct-distances.md).

## Proof depends on

- [Landau–Ramanujan asymptotic](../../../../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/landau-ramanujan-asymptotic.md): the number of positive integers up to $X$ that are sums of two integer squares is $O(X/\sqrt{\log X})$.

Let $m=\lceil\sqrt n\rceil$ and take any $n$ sites of $\{0,\ldots,m-1\}^2$. Every positive squared distance in this set is an integer of the form $a^2+b^2$ with $|a|,|b|\le m-1$, hence at most $2(m-1)^2$. Counting all sums of two squares up to this limit can only overcount the distances realized; squaring is injective on nonnegative distances. Since $m^2$ is of order $n$, the cited estimate and one additional value for zero give the stated bound. Taking a subset of the whole grid cannot introduce a new distance.

## Sources

- P. Erdős, [*On Sets of Distances of n Points*](https://doi.org/10.2307/2305092), *American Mathematical Monthly* 53 (1946), 248–250, the square-grid example.
- L. Guth and N. H. Katz, [*On the Erdős distinct distances problem in the plane*](https://doi.org/10.4007/annals.2015.181.1.2), *Annals of Mathematics* 181 (2015), 155–190, §1, opening paragraph on Erdős's square-grid estimate.
