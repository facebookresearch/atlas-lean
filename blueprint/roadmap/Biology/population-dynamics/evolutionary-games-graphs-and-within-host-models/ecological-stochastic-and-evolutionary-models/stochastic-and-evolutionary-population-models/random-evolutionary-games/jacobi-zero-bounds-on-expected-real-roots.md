# Jacobi-zero bounds on expected real roots

How does the average number of real roots of the symmetric Jacobi-type random polynomial $P_n^{(\alpha,\alpha)}$ relate to the zeros of the Jacobi polynomial of the same degree? This class contains the polynomial of random multiplayer two-strategy games. This page relates that average to the largest Jacobi zero.

**Setting.** In a symmetric $(n+1)$-player game with two strategies $A$ and $B$, let $\xi_i = a_i - b_i$ be the gain sequence: the payoff to an $A$-player minus the payoff to a $B$-player whose $n$ co-players include $i$ $A$-players. The internal equilibria of the replicator dynamics are the positive roots of $P_n(x) = \sum_{i=0}^n \xi_i\binom{n}{i}x^i$. More generally consider

$$P_n^{(\alpha,\beta)}(x) = \sum_{i=0}^n \binom{n+\alpha}{n-i}^{1/2}\binom{n+\beta}{i}^{1/2}\xi_i x^i,$$

with $\alpha,\beta > -1$ and $\xi_0,\dots,\xi_n$ i.i.d. standard normal. The game polynomial is the case $\alpha = \beta = 0$. Let $N_n^{(\alpha,\beta)}$ be the number of real roots of $P_n^{(\alpha,\beta)}$ and let $\mathbb E$ denote expectation. The degree-$n$ Jacobi polynomial is $J_n^{(\alpha,\alpha)}(x) = \sum_{i=0}^n \binom{n+\alpha}{n-i}\binom{n+\alpha}{i}\big(\frac{x-1}{2}\big)^i\big(\frac{x+1}{2}\big)^{n-i}$.

**Theorem.** For every $n \ge 2$ and $\alpha > -1$,

$$\sqrt n\,\frac{1 - s_{n}}{1 + s_{n}} \le \mathbb E N_n^{(\alpha,\alpha)} \le \sqrt n\,\frac{1+s_{n}}{1-s_{n}},$$

where $s_n \in (0,1)$ is the largest root of the degree-$n$ Jacobi polynomial $J_n^{(\alpha,\alpha)}$.

**Remark.** For $\alpha = \beta$ the zeros of $J_n^{(\alpha,\alpha)}$ are symmetric about $0$, and the bound uses this. Without this symmetry the largest zero need not be positive (for $n = 1$, $\alpha = 2$, $\beta = 0$ it is $-1/2$), and no bound of this form is claimed for $\alpha \ne \beta$.

## Expansion

By the Kac–Rice formula, $\mathbb E N_n = \frac{1}{\pi}\int_{\mathbb R}\frac{\sqrt{A_n M_n - B_n^2}}{M_n}\,dx$, where $M_n(x) = \sum_i c_i^2 x^{2i}$ is the variance of $P_n(x)$ and $A_n, B_n$ are the corresponding second moments involving the derivative. The finite-$n$ bounds for $P_n^{(\alpha,\alpha)}$ come from expressing the variance $M_n$ through the Jacobi polynomial, $M_n(x) = (1-x^2)^n J_n^{(\alpha,\alpha)}\big(\frac{1+x^2}{1-x^2}\big)$, so that the symmetric zeros $\pm s_k$ of $J_n^{(\alpha,\alpha)}$ give $M_n(x) = m_n\prod_k (x^2 + r_k)$ with $r_k = (1-s_k)/(1+s_k)$ and $r_k r_{n+1-k} = 1$. This bounds the Kac–Rice density between multiples of $1/(x^2 + r_1)$ and $1/(x^2 + r_n)$.

## Sources

- V. H. Can, M. H. Duong and V. H. Pham, "On the expected number of real roots of random polynomials arising from evolutionary game theory", Communications in Mathematical Sciences 20 (2022), 1613–1636, <https://doi.org/10.4310/cms.2022.v20.n6.a7>; numbering as in arXiv:2010.14198: Theorem 1.1(1), stated again as Theorem 3.2.
