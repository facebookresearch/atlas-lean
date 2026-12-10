# Expected density of random minimizers is 2/(w+1)

This page answers how dense a random minimizer is on average, over a uniformly random string and a uniformly random order of the $k$-mers, when the $k$-mer length $k$ grows at least logarithmically with the window length $w$.

Let $\Sigma = \{0, 1, \dots, \sigma - 1\}$ be a fixed alphabet with $\sigma \ge 2$. A **minimizer** is a triple $(w, k, O)$ with integers $w, k \ge 1$ and a total order $O$ on $\Sigma^k$. A **window** is a string of length $w + k - 1$, i.e. $w$ overlapping $k$-mers; the minimizer maps a window to the position of its $O$-smallest $k$-mer, ties broken by taking the leftmost one. Given a string $S$, a position is **selected** if it is picked in at least one window of $S$. The **density** of the minimizer is the expected fraction of selected $k$-mer positions in a sufficiently long uniformly random string, whose characters are chosen independently and uniformly from $\Sigma$. With $O$ a uniformly random permutation of $\Sigma^k$ the scheme is a **random minimizer**.

Here $k$ is a function of $w$, $\log_\sigma$ is the logarithm to base $\sigma$, and $o(1/w)$ stands for a term whose product with $w$ tends to $0$ as $w \to \infty$.

**Theorem (density of random minimizers).** If $k > (3 + \epsilon) \log_\sigma (w + 1)$ for some fixed $\epsilon > 0$, the expected density of a random minimizer, over both the random string and the random order, is

$$\frac{2}{w + 1} + o\!\left(\frac{1}{w}\right) \qquad (w \to \infty).$$

This recovers, without the earlier heuristic independence assumptions on the string, the classical estimate $2/(w+1)$ for winnowing and minimizer schemes.

## Expansion

*Theorem.* A **context** is a string of length $w + k$, i.e. two consecutive windows (equivalently $w + 1$ consecutive $k$-mers); it is **charged** if the minimizer picks different positions in its first and its last window. The density equals the probability that a uniformly random context $c \in \Sigma^{w+k}$ is charged ([Density by counting charged contexts](density-by-counting-charged-contexts.md)), and a context is charged exactly when the minimizer picks its first or its last $k$-mer ([Charged contexts pick a boundary k-mer](charged-contexts-pick-a-boundary-k-mer.md)). Let $I(c)$ be the event that the $w + 1$ $k$-mers of $c$ are not all distinct. Under the stated growth of $k$, a random context has $P(I(c)) = o(1/w)$. If all $k$-mers are distinct, then under a uniformly random order each of the $w + 1$ $k$-mers is the minimum with probability exactly $1/(w+1)$; by the second fact the context is charged exactly when the minimum is the first or the last $k$-mer, two disjoint events, so $P_O(c \text{ charged} \mid \overline{I(c)}) = 2/(w+1)$. Hence

$$\Big(1 - o(1/w)\Big)\frac{2}{w+1} \le P_{c,O}(c \text{ charged}) \le P(I(c)) + \frac{2}{w+1} = \frac{2}{w+1} + o(1/w).$$

## Sources

- H. Zheng, C. Kingsford and G. Marçais, "Improved design and analysis of practical minimizers", Bioinformatics 36 (Suppl. 1) (2020), Section 2.3.1 (Theorem 3), <https://doi.org/10.1093/bioinformatics/btaa472> (PMC8248892).
