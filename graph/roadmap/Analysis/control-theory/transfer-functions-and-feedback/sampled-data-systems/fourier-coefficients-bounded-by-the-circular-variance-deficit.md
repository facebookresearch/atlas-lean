# The Fourier coefficients of a probability measure on the circle are bounded by its deficit of least mean squared circular distance below $\pi^2/3$

For a Borel probability measure $\mu$ on $\mathbb T=\mathbb R/2\pi\mathbb Z$ and $c\in\mathbb R$ write $d(\theta,c)=\min_{k\in\mathbb Z}|\theta-c+2\pi k|$, for any representative of $\theta$, and $\Phi_\mu(c)=\int d(\theta,c)^2\,d\mu(\theta)$. The function $\Phi_\mu$ is continuous and $2\pi$-periodic, so it attains its minimum $m(\mu)=\min_c\Phi_\mu(c)$. Write $\widehat\mu(k)=\int e^{-ik\theta}\,d\mu(\theta)$; this is the coefficient of index $-k$ in the convention of [Fourier coefficients of a measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md), and $|\widehat\mu(-k)|=|\widehat\mu(k)|$.

**Lemma.** For every integer $k\neq0$,

$$
|\widehat\mu(k)|\le\frac{k^2}2\Bigl(\frac{\pi^2}3-m(\mu)\Bigr).
$$

## Depends on

- [Fourier coefficients of a measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md)
- [Averaging the mean squared circular distance of a probability measure on the circle over all centers gives $\pi^2/3$](average-circular-variance-over-centers.md), for $\Phi_\mu$ and $m(\mu)$.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for the integral of $(\theta,c)\mapsto d(\theta,c)^2\bigl(1+\cos(k(c-c_0))\bigr)$.
- [The interval integral of the product rule](../../../real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md), applied twice: $\int_{-\pi}^{\pi}u^2e^{iku}\,du=4\pi(-1)^k/k^2$, so $\frac1{2\pi}\int_0^{2\pi}d(\theta,c)^2e^{ikc}\,dc=e^{ik\theta}\,\frac{2(-1)^k}{k^2}$ by periodicity.
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): the weight $1+\cos(k(c-c_0))$ is nonnegative with mean $1$, so its weighted mean of $\Phi_\mu$ is at least $m(\mu)$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
