# A term of a nonnegative nonincreasing sequence, times its number of predecessors including itself, is at most the sum of the sequence

Use indices $j,n=0,1,2,\ldots$. Let $(c_n)$ be a sequence of real numbers with $c_n\ge0$ and $c_{n+1}\le c_n$ for every $n$.

**Lemma.** For every $n\ge0$,

$$
(n+1)\,c_n\ \le\ \sum_{j=0}^{n}c_j\ \le\ \sum_{j\ge0}c_j,
$$

where the last sum is taken in $[0,\infty]$. In particular, if $\sum_{j\ge0}c_j=C<\infty$, then $c_n\le C/(n+1)$ for every $n$.

## Depends on

- Only the order and addition of real numbers, and sums of nonnegative series in $[0,\infty]$, are used (plain text).

## Proof depends on

- [Termwise comparison of finite sums](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md), for comparing $\sum_{j\le n}c_n$ with $\sum_{j\le n}c_j$.
- [The supremum of initial partial sums](../../../../Topology/infinite-sums/extended-nonnegative-series-as-suprema-of-partia/the-supremum-of-initial-partial-sums.md), for bounding a partial sum by the total sum in $[0,\infty]$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
