# Univariate median-of-means estimator

Set $m=\lfloor n/k\rfloor$. Split the first $km$ of the $n$ observations into $k$ consecutive blocks of size $m$, discard the remaining $n-km$, and take the upper sample median of the block means.

Let $n \ge 1$ and $1 \le k \le n$ be integers, and set $m = \lfloor n / k \rfloor \ge 1$. Partition the first $k m$ indices $\{0, \dots, k m - 1\}$ into $k$ pairwise disjoint blocks $B_0, \dots, B_{k-1}$ of cardinality $|B_j| = m$, explicitly $B_j = \{j m + t : 0 \le t < m\}$ for $0 \le j < k$.

Given real observations $X_0, \dots, X_{n-1}$, the **$j$-th block mean** is

$$
\bar{X}_j = \frac{1}{m} \sum_{i \in B_j} X_i \qquad (0 \le j < k),
$$

and the **univariate median-of-means estimator** is the sample median of the block means:

$$
\hat{\mu}_{\mathrm{MoM}}(X_0, \dots, X_{n-1}; k) = \operatorname{med}(\bar{X}_0, \dots, \bar{X}_{k-1}),
$$

where $\operatorname{med}(y_0, \dots, y_{k-1}) = \inf\{y_j : k < 2 \cdot \#\{i : y_i \le y_j\}\}$.

## Remarks

The source's claims beyond the statement above. Lugosi and Mendelson (Section 2.1, immediately before Theorem 2) partition all of $[n]$ into $k$ blocks, "each of size $|B_i|\ge\lfloor n/k\rfloor\ge 2$", where the statement above discards the remaining $n-km$ observations. Their median is an observed value with at least half of the values on either side: "If several indices $i$ fit the above description, we take the smallest one." The statement above takes the upper median instead.

## Sources

- A. S. Nemirovski and D. B. Yudin, *Problem Complexity and Method Efficiency in Optimization*, Wiley-Interscience (1983), Chapter 6.
- M. R. Jerrum, L. G. Valiant, and V. V. Vazirani, *Random generation of combinatorial structures from a uniform distribution*, Theoretical Computer Science 43 (1986), 169–188, Lemma 6.1. <https://doi.org/10.1016/0304-3975(86)90174-X>
- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Section 2.1. <https://doi.org/10.1007/s10208-019-09427-x>
