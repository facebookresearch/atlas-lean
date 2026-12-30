# The largest optimal root of the interval recurrence

Let $R$ be a linearly ordered set with an addition and a zero, such as $\mathbb{R}$, and let $c$ be the
[interval recurrence](interval-recurrence.md) with a weight $w$ valued in $R$. For natural numbers $i < j$, the **largest optimal
root** $K(i, j)$ is the largest $k$ with $i < k \le j$ that minimizes $c(i, k - 1) + c(k, j)$, that is, such that

$$
c(i, k - 1) + c(k, j) \le c(i, k' - 1) + c(k', j) \qquad \text{for every } k' \text{ with } i < k' \le j.
$$

It is defined only for $i < j$.

## Sources

- F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", Proceedings of the 12th ACM Symposium on Theory of Computing (STOC), 1980; Section 2 and Example 2 of its technical report version, Xerox PARC CSL-80-4, 1980.
