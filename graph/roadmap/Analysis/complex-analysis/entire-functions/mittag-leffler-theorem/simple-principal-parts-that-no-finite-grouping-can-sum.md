# A family of principal parts that no grouping can sum

At each positive integer $p$ prescribe the simple principal part

$$P_p(z)=\frac{-p}{z-p}.$$

Consider any enumeration $B_1,B_2,\ldots$ of disjoint, nonempty finite blocks whose union is $\{1,2,3,\ldots\}$. Form one term per block by adding the prescribed principal parts without any corrections. At every positive real $x$ that is not an integer, the series

$$\sum_{j=1}^{\infty}\left(\sum_{p\in B_j}P_p(x)\right)$$

fails to converge: its successive partial sums have no real limit. Thus regrouping alone does not always turn prescribed principal parts into a convergent Mittag-Leffler series.

This example is a special case of what is proved here. More generally, the proof allows any real $x$, where at a pole $x=p$ the undefined term $P_p(p)$ is read as $0$. It also allows blocks to repeat and allows empty blocks, provided that every positive integer lies in exactly one of the distinct finite blocks.

## Related topics

- [Mittag-Leffler theorem for a sequence of poles with polynomial principal parts](mittag-leffler-2.md): the existence theorem allows polynomial corrections to the principal parts. The example concerns only the uncorrected block sums and does not contradict meromorphic existence.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=219), v1.10 (November 5, 2026), §9.4, Example 9.4.3, printed p. 219, following Theorem 9.4.1. The example gives the argument for failure of all groupings. Finding explicit correction terms is posed as an exercise in Exercise 9.4.2, p. 219, and is not claimed here.
