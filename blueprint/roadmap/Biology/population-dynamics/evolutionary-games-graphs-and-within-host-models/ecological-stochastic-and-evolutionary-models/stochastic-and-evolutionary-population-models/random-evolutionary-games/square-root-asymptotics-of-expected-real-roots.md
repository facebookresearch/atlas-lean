# Square-root asymptotics of expected real roots

How many real roots does a random polynomial with binomial-power or Jacobi-type weights have on average as its degree grows? This page answers that question for two classes of random polynomials. Both classes contain the polynomial whose positive roots are the internal equilibria of a random multiplayer two-strategy game.

**Setting.** In an infinite population playing a symmetric $(n+1)$-player game with two strategies $A$ and $B$, let $a_i$ ($b_i$) be the payoff to an $A$- ($B$-) player whose $n$ co-players include $i$ $A$-players, and let $\xi_i = a_i - b_i$ be the gain sequence. With $y$ the frequency of $A$, the internal equilibria of the replicator dynamics are the roots $y \in (0,1)$ of $\sum_{i=0}^n \xi_i\binom{n}{i}y^i(1-y)^{n-i} = 0$. With $x = y/(1-y)$ they are the positive roots of

$$P_n(x) = \sum_{i=0}^n \xi_i\binom{n}{i}x^i.$$

For random games with $\xi_i$ i.i.d. standard normal, the expected number of internal equilibria is half the expected number $\mathbb E N_n$ of real roots. More generally consider

$$P_n^{(\gamma)}(x) = \sum_{i=0}^n \xi_i\binom{n}{i}^{\gamma}x^i, \qquad P_n^{(\alpha,\beta)}(x) = \sum_{i=0}^n \binom{n+\alpha}{n-i}^{1/2}\binom{n+\beta}{i}^{1/2}\xi_i x^i,$$

with $\gamma > 0$, $\alpha,\beta > -1$ and $\xi_0,\dots,\xi_n$ i.i.d. standard normal. The game polynomial is the case $\gamma = 1$, or $\alpha = \beta = 0$. Let $N_n^{(\gamma)}$ and $N_n^{(\alpha,\beta)}$ be the numbers of real roots of $P_n^{(\gamma)}$ and $P_n^{(\alpha,\beta)}$, and let $\mathbb E$ denote expectation. For $\gamma = 0$, $P_n^{(0)}(x) = \sum_{i=0}^n \xi_i x^i$ is the Kac polynomial. The notation $u_n \sim v_n$ means $u_n/v_n \to 1$, and $\ln$ is the natural logarithm.

**Theorem.** As $n \to \infty$,

$$\mathbb E N_n^{(\gamma)} \sim \sqrt{2\gamma n}, \qquad \mathbb E N_n^{(\alpha,\beta)} \sim \sqrt{2n}.$$

**Remarks.** In particular a random $(n+1)$-player two-strategy game has on average $\sim\sqrt{n/2}$ internal equilibria. There is also a discontinuity at $\gamma = 0$, where the Kac polynomial gives $\mathbb E N_n \sim \frac{2}{\pi}\ln n$, with $N_n$ here counting the real roots of the Kac polynomial.

## Expansion

By the Kac–Rice formula, $\mathbb E N_n = \frac{1}{\pi}\int_{\mathbb R}\frac{\sqrt{A_n M_n - B_n^2}}{M_n}\,dx$, where $M_n(x) = \sum_i c_i^2 x^{2i}$ is the variance of $P_n(x)$ and $A_n, B_n$ are the corresponding second moments involving the derivative. For binomial-power coefficients the sum $M_n$ is dominated by a Gaussian window of indices around $i \approx n x^{1/\gamma}/(1 + x^{1/\gamma})$. A Laplace-method evaluation of $M_n$ and $A_nM_n - B_n^2$ on that window, followed by integration over $x$, gives $\sqrt{2\gamma n}$, and the region of small $x$ contributes only $o(\sqrt n)$. Equilibria of random multiplayer games are therefore far more numerous than for Kac-type polynomials but still a vanishing fraction of the $n$ possible.

## Sources

- V. H. Can, M. H. Duong and V. H. Pham, "On the expected number of real roots of random polynomials arising from evolutionary game theory", Communications in Mathematical Sciences 20 (2022), 1613–1636, <https://doi.org/10.4310/cms.2022.v20.n6.a7>; numbering as in arXiv:2010.14198: Theorem 1.2.
