# A family of principal parts that no grouping can sum

At each positive integer $p$ prescribe the simple principal part

$$P_p(z)=\frac{-p}{z-p}.$$

Consider any enumeration $B_1,B_2,\ldots$ of disjoint, nonempty finite blocks whose union is $\{1,2,3,\ldots\}$. Form one term per block by adding the prescribed principal parts without any corrections. At every positive real $x$ that is not an integer, the series

$$\sum_{j=1}^{\infty}\left(\sum_{p\in B_j}P_p(x)\right)$$

fails to converge. Thus regrouping alone does not always turn prescribed principal parts into a convergent Mittag-Leffler series.

## Depends on

- [Principal part with finitely many coefficients](principal-part.md): at the simple pole $p$ only the coefficient of $(z-p)^{-1}$ is nonzero; that coefficient is $-p$.
- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md): each pole index is used exactly once, in a finite block. The order of the blocks is arbitrary.
- [Convergence of a series in order](../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): at the real test point the block sums are real numbers; convergence means convergence of their successive partial sums.

## Proof depends on

- [Terms of a convergent series tend to zero](../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum-tendsto-zero.md): fix $x>0$ outside the positive integers. As $p\to\infty$, $P_p(x)=p/(p-x)\to1$, so all but finitely many individual terms exceed $1/2$. Only finitely many blocks contain an exceptional index. Every remaining block is nonempty and its sum exceeds $1/2$, contradicting the necessary zero-term limit.

## Related topics

- [Mittag-Leffler theorem for a sequence of poles with polynomial principal parts](mittag-leffler-2.md): the existence theorem allows polynomial corrections to the principal parts. The example concerns only the uncorrected block sums and does not contradict meromorphic existence.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=219), v1.10 (November 5, 2026), §9.4, Example 9.4.3, printed p. 219, following Theorem 9.4.1. The example gives the argument for failure of all groupings. Finding explicit correction terms is posed as an exercise in Exercise 9.4.2, p. 219, and is not claimed here.
