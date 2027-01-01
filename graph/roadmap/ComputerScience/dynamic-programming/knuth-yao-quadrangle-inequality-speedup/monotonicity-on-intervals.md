# Monotonicity on intervals

Let $R$ be a set with a relation $\le$, such as $\mathbb{R}$, let $n \in \mathbb{N}$, and let $f$ assign a value $f(i, j) \in R$ to
every interval $0 \le i \le j \le n$ of natural numbers. The function $f$ is **monotone on intervals** if

$$
f(i', j) \le f(i, j') \qquad \text{whenever } i \le i' \le j \le j' \le n,
$$

that is, whenever the interval $[i', j]$ is contained in the interval $[i, j']$.

## Sources

- F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", Proceedings of the 12th ACM Symposium on Theory of Computing (STOC), 1980; Section 2 and Example 2 of its technical report version, Xerox PARC CSL-80-4, 1980.
