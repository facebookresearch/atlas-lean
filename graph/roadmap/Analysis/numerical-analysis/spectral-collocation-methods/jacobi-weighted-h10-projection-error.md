# Error of the weighted $H^1_0$ Jacobi projection

Let $I = (-1, 1)$, let $-1 < \alpha, \beta < 1$, and let $\omega^{\alpha,\beta}(x) = (1 - x)^\alpha (1 + x)^\beta$ be the Jacobi weight. For real $a, b$ write $\|v\|_{\omega^{a,b}} = \bigl(\int_{-1}^{1} v^2 \omega^{a,b} \, dx\bigr)^{1/2}$ and $L^2_{\omega^{a,b}}(I) = \{v : \|v\|_{\omega^{a,b}} < \infty\}$. Let $H^1_{0,\omega^{\alpha,\beta}}(I)$ be the space of $u \in L^2_{\omega^{\alpha,\beta}}(I)$ with weak derivative $u' \in L^2_{\omega^{\alpha,\beta}}(I)$ and $u(\pm 1) = 0$, and for an integer $m \ge 1$ let

$$
H^m_{\omega^{\alpha-1,\beta-1},*}(I) = \bigl\{ u : \partial_x^k u \in L^2_{\omega^{\alpha-1+k,\,\beta-1+k}}(I) \text{ for } 0 \le k \le m \bigr\}.
$$

For an integer $N \ge 1$ let $\mathcal{P}_N$ be the real polynomials of degree at most $N$ and $\mathcal{P}^0_N = \{v \in \mathcal{P}_N : v(\pm 1) = 0\}$ (so $\mathcal{P}^0_1 = \{0\}$). For $u \in H^1_{0,\omega^{\alpha,\beta}}(I)$ let $\pi^{1,0}_N u \in \mathcal{P}^0_N$ be its orthogonal projection for the inner product $(u, v) \mapsto \int_{-1}^{1} u' v' \omega^{\alpha,\beta} \, dx$, that is,

$$
\int_{-1}^{1} \bigl(u - \pi^{1,0}_N u\bigr)'(x) \, v'(x) \, \omega^{\alpha,\beta}(x) \, dx = 0 \qquad \text{for every } v \in \mathcal{P}^0_N .
$$

Then for every integer $m \ge 1$ there is a constant $C > 0$ such that for every integer $N \ge m$ and every $u \in H^1_{0,\omega^{\alpha,\beta}}(I) \cap H^m_{\omega^{\alpha-1,\beta-1},*}(I)$,

$$
\bigl\| \partial_x \bigl(u - \pi^{1,0}_N u\bigr) \bigr\|_{\omega^{\alpha,\beta}} \le C \, N^{1-m} \, \|\partial_x^m u\|_{\omega^{\alpha+m-1,\,\beta+m-1}} .
$$

The Chebyshev weight is the case $\alpha = \beta = -\tfrac{1}{2}$.

## Depends on

None.

## Proof depends on

- Error of the $L^2_{\omega^{\alpha,\beta}}$-orthogonal Jacobi projection in the non-uniformly weighted norms $\|\partial_x^l (\cdot)\|_{\omega^{\alpha+l,\beta+l}}$ (Shen and Tang, Theorem 1.8.1).
- The bound $\int_{-1}^{1} (\omega^{\alpha,\beta})^{-1} \, dx < \infty$ for $\alpha, \beta < 1$.

## Sources

- J. Shen and T. Tang, [*Spectral and High-Order Methods with Applications*](https://www.math.purdue.edu/~shen7/sp_intro12/book.pdf), Science Press, Beijing, 2006, Section 1.8, (1.8.1)–(1.8.2), p. 61, and Definition 1.8.1 with (1.8.21)–(1.8.22) and Theorem 1.8.3 with its proof, (1.8.23)–(1.8.25), pp. 64–65.
