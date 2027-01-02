# The interval recurrence

Let $R$ be a linearly ordered set with an addition and a zero, such as $\mathbb{R}$, and let $w(i, j) \in R$ be given for all
natural numbers $i, j$. The **interval recurrence** with weight $w$ defines $c(i, j) \in R$ by $c(i, j) = 0$ for $j \le i$, in
particular $c(i, i) = 0$, and

$$
c(i, j) = w(i, j) + \min_{i < k \le j} \bigl(c(i, k - 1) + c(k, j)\bigr) \qquad \text{for } i < j.
$$

An index $k$ with $i < k \le j$ is called a root for $(i, j)$. The value $c(i, j)$ depends only on the weights $w(i', j')$ with
$i \le i' \le j' \le j$. No compatibility of the order with the addition is assumed.

## Sources

- F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", Proceedings of the 12th ACM Symposium on Theory of Computing (STOC), 1980; Section 2 and Example 2 of its technical report version, Xerox PARC CSL-80-4, 1980.
