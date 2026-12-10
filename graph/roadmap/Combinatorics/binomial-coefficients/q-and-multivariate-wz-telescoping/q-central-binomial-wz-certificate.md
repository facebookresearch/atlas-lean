# q-WZ certificate for the q-Vandermonde central binomial identity

The $q$-Vandermonde central-binomial identity $\sum_{k=0}^n q^{k^2} \binom{n}{k}_q^2 = \binom{2n}{n}_q$ is certified for all $n \ge 0$ by an explicit rational $q$-WZ pair that specializes to the classical central-binomial WZ certificate as $q \to 1$.

Let $K$ be a field of characteristic $0$ and let $q$ be an indeterminate over $K$ (or a nonzero scalar in $K$ that is not a root of unity, so $1 - q^m \neq 0$ and $1 + q^m \neq 0$ for all integers $m \ge 1$). Using the Gaussian binomial coefficient $\binom{n}{k}_q$ (set to $0$ for $k < 0$ or $k > n$), define the $q$-hypergeometric terms for every $n \ge 0$ and $k \in \mathbb{Z}$:

$$
F_q(n, k) = \frac{q^{k^2} \binom{n}{k}_q^2}{\binom{2n}{n}_q}, \qquad G_q(n, k) = \frac{q^{(k - 1)^2}\bigl(q^{3n + 2} + q^{2n + 1} - 2 q^{n + k}\bigr)}{(1 - q^{2n + 1})(1 + q^{n + 1})\binom{2n}{n}_q}\, \binom{n}{k - 1}_q^2,
$$

with rational $q$-WZ certificate

$$
R_q(n, k) = \frac{q^{1 - 2k} (1 - q^k)^2 \bigl(q^{3n + 2} + q^{2n + 1} - 2 q^{n + k}\bigr)}{(1 - q^{2n + 1})(1 + q^{n + 1})(1 - q^{n + 1 - k})^2} \in K(q, q^n, q^k).
$$

Then $G_q(n, k) = R_q(n, k)\, F_q(n, k)$ for all $0 \le k \le n$, $G_q(n, k)$ is supported on $1 \le k \le n + 1$ with removable-singularity value $G_q(n, n + 1) = -q^{(n+1)^2}/\binom{2n+2}{n+1}_q = -F_q(n + 1, n + 1)$, and

$$
F_q(n + 1, k) - F_q(n, k) = G_q(n, k + 1) - G_q(n, k)
$$

holds for all $n \ge 0$ and all $k \in \mathbb{Z}$. Summing over $0 \le k \le n + 1$ telescopes to $S_q(n + 1) - S_q(n) = G_q(n, n + 2) - G_q(n, 0) = 0$ for $S_q(n) = \sum_{k=0}^{n} F_q(n, k)$, whence $S_q(n) = S_q(0) = 1$ and $\sum_{k=0}^{n} q^{k^2} \binom{n}{k}_q^2 = \binom{2n}{n}_q$ for all $n \ge 0$.

## Remarks

Taking the limit $q \to 1$ recovers the classical rational certificate on [Wilf–Zeilberger certificate for the central binomial square sum](../wilf-zeilberger-creative-telescoping/central-binomial-square-wz-certificate.md), namely $R_q(n, k) \to \frac{k^2(2k - 3n - 3)}{2(2n + 1)(n + 1 - k)^2}$.

## Depends on

- [Basic (q-) hypergeometric and q-proper terms](q-hypergeometric-term.md)
- [Gaussian binomial coefficient](../../symmetric-functions-q-analogues/gaussian-binomial-coefficients/gauss-binom.md)

## Proof depends on

- [Basic (q-) hypergeometric and q-proper terms](q-hypergeometric-term.md)
- [Gaussian binomial coefficient](../../symmetric-functions-q-analogues/gaussian-binomial-coefficients/gauss-binom.md)

## Sources

- T. H. Koornwinder, "On Zeilberger's algorithm and its $q$-analogue," *J. Comput. Appl. Math.* 48 (1993), 91–111 (§4, $q$-Chu–Vandermonde WZ certification), <https://doi.org/10.1016/0377-0427(93)90317-5>.
- G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Cambridge University Press (2004), Chapter 1 (§1.5, $q$-Vandermonde summation), <https://doi.org/10.1017/CBO9780511526254>.
