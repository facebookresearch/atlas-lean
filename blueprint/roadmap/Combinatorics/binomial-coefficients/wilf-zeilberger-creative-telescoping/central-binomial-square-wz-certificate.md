# Wilf–Zeilberger certificate for the central binomial square sum

The normalized central-binomial term $F(n, k) = \binom{n}{k}^2 / \binom{2n}{n}$ and rational certificate $R(n, k) = \frac{k^2(2k - 3n - 3)}{2(2n+1)(n+1-k)^2}$ form a compactly supported WZ pair certifying $\sum_{k=0}^n \binom{n}{k}^2 = \binom{2n}{n}$ for all $n \ge 0$.

For every integer $n \ge 0$ and every integer $k \in \mathbb{Z}$ (with the convention $\binom{n}{j} = 0$ for $j < 0$ or $j > n$), define

$$
F(n, k) = \frac{\binom{n}{k}^2}{\binom{2n}{n}}, \qquad G(n, k) = \frac{2k - 3n - 3}{2(2n + 1)\binom{2n}{n}}\, \binom{n}{k - 1}^2,
$$

together with the rational certificate

$$
R(n, k) = \frac{k^2 (2k - 3n - 3)}{2(2n + 1)(n + 1 - k)^2} \in \mathbb{Q}(n, k).
$$

Then:

1. **Certificate relation and removable boundary singularity:** For all integers $n \ge 0$ and $0 \le k \le n$, the denominator $2(2n + 1)(n + 1 - k)^2$ is strictly positive and $G(n, k) = R(n, k)\, F(n, k)$ holds identically, since $k\binom{n}{k} = (n + 1 - k)\binom{n}{k - 1}$ for $1 \le k \le n$ and $R(n, 0) = G(n, 0) = 0$. At $k = n + 1$, where $R(n, k)$ has a pole and $F(n, n + 1) = 0$, the cancelled binomial formula assigns the nonzero removable-singularity value $G(n, n + 1) = -\frac{n + 1}{2(2n + 1)\binom{2n}{n}} = -F(n + 1, n + 1)$. For $n = 3$, the certificate values are $R(3, 1) = -5/63$, $R(3, 2) = -4/7$, and $R(3, 3) = -27/7$.
2. **Exact WZ identity on $\mathbb{N} \times \mathbb{Z}$:** For all $n \ge 0$ and $k \in \mathbb{Z}$,

$$
F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k).
$$

On $0 \le k \le n$, dividing by $F(n, k) > 0$ and clearing $2(2n + 1)(n + 1 - k)^2 > 0$ reduces this identity to the exact polynomial identity in $\mathbb{Z}[n, k]$

$$
(n + 1)^3 - 2(2n + 1)(n + 1 - k)^2 = (2k - 3n - 1)(n + 1 - k)^2 - k^2(2k - 3n - 3),
$$

while at $k = n + 1$ both sides equal $1 / \binom{2n + 2}{n + 1}$, and for $k < 0$ or $k \ge n + 2$ both sides vanish identically.
3. **Compact-support telescoping:** For every $n \ge 0$, $\operatorname{supp}_k F(n, \cdot) = \{0, \dots, n\}$ and $\operatorname{supp}_k G(n, \cdot) = \{1, \dots, n + 1\}$, so $G(n, 0) = G(n, n + 2) = 0$. Summing over $k \in \mathbb{Z}$ telescopes to $S(n + 1) - S(n) = G(n, n + 2) - G(n, 0) = 0$ for $S(n) = \sum_{k=0}^{n} F(n, k)$, whence $S(n) = S(0) = 1$ and $\sum_{k=0}^{n} \binom{n}{k}^2 = \binom{2n}{n}$ for all $n \ge 0$.

## Remarks

The underlying equality $\sum_{k=0}^{n} \binom{n}{k}^2 = \binom{2n}{n}$ also follows directly from [Vandermonde's identity](../binomial-sums/vandermonde-identity.md); the theorem here certifies the identity via its self-contained rational WZ pair and removable-singularity boundary mate.

## Depends on

- [Wilf–Zeilberger pair and rational certificate](wilf-zeilberger-pair.md)
- [Finite-support Wilf–Zeilberger telescoping theorem](wz-compact-support-telescoping-theorem.md)

## Proof depends on

- [Wilf–Zeilberger pair and rational certificate](wilf-zeilberger-pair.md)
- [Finite-support Wilf–Zeilberger telescoping theorem](wz-compact-support-telescoping-theorem.md)

## Sources

- H. S. Wilf and D. Zeilberger, "Rational functions certify combinatorial identities," *J. Amer. Math. Soc.* 3 (1990), 147–158 (§1–§2), <https://doi.org/10.1090/S0894-0347-1990-1007910-7>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 7 (§7.1–§7.2), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
