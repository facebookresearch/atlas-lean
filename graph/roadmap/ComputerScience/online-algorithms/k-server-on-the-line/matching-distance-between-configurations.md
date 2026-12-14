# Matching distance between server configurations

For configurations $s, s' : [k] \to M$ of $k$ servers in a metric space $(M, d)$, the *matching distance* is

$$
d_{\mathrm{match}}(s, s') = \min_{\pi \in S_k} \sum_{i=1}^k d\left(s_i, s'_{\pi(i)}\right),
$$

the cheapest cost of moving the servers of $s$ onto those of $s'$ when relabelling is free, in the [$k$-server problem](../paging-and-k-server/the-k-server-problem.md).

## Remarks

The matching distance is a pseudometric on configurations: it is [nonnegative](../paging-and-k-server/match-dist-nonneg.md), [zero from a configuration to itself](../paging-and-k-server/match-dist-self.md), [symmetric](../paging-and-k-server/match-dist-comm.md) and [satisfies the triangle inequality](../paging-and-k-server/match-dist-triangle.md). A schedule from $s$ that ends in $s'$ [costs at least](../paging-and-k-server/match-dist-last-config-le-trace-cost.md) $d_{\mathrm{match}}(s, s')$.

## Sources

- M. S. Manasse, L. A. McGeoch and D. D. Sleator, "Competitive Algorithms for Server Problems", Journal of Algorithms 11(2), 1990.
- A. Borodin and R. El-Yaniv, "Online Computation and Competitive Analysis", Cambridge University Press, 1998.
