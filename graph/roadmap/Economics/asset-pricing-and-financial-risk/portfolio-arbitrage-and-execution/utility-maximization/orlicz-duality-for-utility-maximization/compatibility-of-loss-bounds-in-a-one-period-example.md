# Compatibility of loss bounds in a one-period example

In the [Orlicz space setting for utility maximization](orlicz-space-setting-for-utility-maximization.md), take a single period with $S_0 = 1$, $\Omega = \mathbb R$ with the Borel σ-field and law $\psi(x)\,dx$, $S_1(x) = x$, the exponential utility $u(x) = -e^{-x}$ and $W = 1 + |S_1|$. Then:

1. if $\psi$ is a Gaussian density, $W$ is compatible;
2. if $\psi(x) = \frac\lambda2e^{-\lambda|x|}$ with $\lambda > 0$, then $E[u(-\alpha W)] > -\infty$ exactly for $0 \le \alpha < \lambda$, so $W$ is weakly compatible but not compatible;
3. if $\psi(x) = \frac{1}{\pi(1 + x^2)}$, then $E[u(-\alpha W)] > -\infty$ only for $\alpha = 0$, so $W$ is not weakly compatible.

## Depends on

- [Orlicz space setting for utility maximization](orlicz-space-setting-for-utility-maximization.md)

## Proof

Here $u(-\alpha W) = -e^{\alpha W} = -e^\alpha e^{\alpha|S_1|}$, so $E[u(-\alpha W)] > -\infty$ exactly when $\int_{\mathbb R} e^{\alpha|x|}\psi(x)\,dx < \infty$.

1. For a Gaussian density with variance $s^2 > 0$, $e^{\alpha|x|}\psi(x)$ is bounded by a constant times $e^{\alpha|x| - (x - m)^2/(2s^2)}$, which is integrable for every $\alpha$.
2. For the two-sided exponential density,

    $$\int e^{\alpha|x|}\frac\lambda2e^{-\lambda|x|}\,dx = \lambda\int_0^\infty e^{(\alpha - \lambda)x}\,dx$$

    which is finite exactly when $\alpha < \lambda$.

3. For the Cauchy density and $\alpha > 0$, $e^{\alpha|x|} \ge 1 + x^2$ for all large $|x|$, so the integrand is at least $1/\pi$ there and the integral diverges; for $\alpha = 0$ it equals $1$.

## Sources

- S. Biagini and M. Frittelli, "A unified framework for utility maximization problems: an Orlicz space approach", *The Annals of Applied Probability* 18(3):929–966, 2008, <https://doi.org/10.1214/07-AAP469>, read from the IMS electronic reprint arXiv:0806.2582v1, which differs from the original only in pagination and typographic detail: Section 1, Example 4.
