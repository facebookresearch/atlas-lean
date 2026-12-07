# Nonzero boundary remainder in truncated central-binomial WZ telescoping

Dropping natural boundary vanishing in the central-binomial WZ pair by truncating the summation range to $0 \le k \le m < n$ produces a strictly nonzero boundary term $G(n, m + 1) - G(n, 0) < 0$, yielding an inhomogeneous recurrence.

Let $(F, G)$ be the central-binomial Wilf–Zeilberger pair $F(n, k) = \binom{n}{k}^2 / \binom{2n}{n}$ and $G(n, k) = \frac{2k - 3n - 3}{2(2n + 1)\binom{2n}{n}} \binom{n}{k - 1}^2$. For any integer $n \ge 1$ and any truncation upper bound $m \in \mathbb{Z}$ with $0 \le m < n$, define the partial sum $T(n, m) = \sum_{k=0}^{m} F(n, k)$. Summing the exact WZ identity $F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k)$ over $0 \le k \le m$ gives

$$
T(n + 1, m) - T(n, m) = G(n, m + 1) - G(n, 0) = \frac{2m - 3n - 1}{2(2n + 1)\binom{2n}{n}}\, \binom{n}{m}^2.
$$

Because $0 \le m \le n - 1$, one has $\binom{n}{m} \ge 1$, $2(2n + 1)\binom{2n}{n} > 0$, and $2m - 3n - 1 \le -n - 3 < 0$. Hence

$$
G(n, m + 1) - G(n, 0) < 0 \qquad \text{for every } n \ge 1 \text{ and every } 0 \le m < n.
$$

In particular, at $n = 3$ one obtains $G(3, 2) - G(3, 0) = -9/35$ for $m = 1$ and $G(3, 3) - G(3, 0) = -27/140$ for $m = 2$. Consequently, the natural-boundary vanishing hypothesis of the finite-support WZ telescoping theorem cannot be dropped: truncated binomial sums satisfy an inhomogeneous first-order recurrence with an explicit nonzero boundary forcing term rather than the homogeneous invariance $S(n + 1) = S(n)$.

## Depends on

- [Wilf–Zeilberger pair and rational certificate](wilf-zeilberger-pair.md)
- [Wilf–Zeilberger certificate for the central binomial square sum](central-binomial-square-wz-certificate.md)

## Proof depends on

- [Wilf–Zeilberger pair and rational certificate](wilf-zeilberger-pair.md)
- [Wilf–Zeilberger certificate for the central binomial square sum](central-binomial-square-wz-certificate.md)

## Sources

- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 6 and Chapter 7 (§7.1–§7.2), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 5 (§5.5), <https://doi.org/10.1007/978-3-7091-0445-3>.
