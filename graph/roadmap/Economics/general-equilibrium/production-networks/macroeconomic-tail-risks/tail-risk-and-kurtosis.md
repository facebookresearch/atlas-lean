# Tail risk and kurtosis

Let $\sigma > 0$ and $p \in (0, 1]$. Let $y$ have the mixture distribution which, with probability $p$, is the symmetric exponential (Laplace) distribution with mean $0$ and variance $\sigma^2$, and with probability $1 - p$ is the uniform distribution with mean $0$ and variance $\sigma^2$. Write $\kappa_z = E[z^4]/E[z^2]^2 - 3$ for the excess kurtosis of a centered variable $z$.

**Theorem.**

1. $\kappa_y = (1-p)\kappa_{\mathrm{uni}} + p\,\kappa_{\exp}$, where $\kappa_{\mathrm{uni}} = -6/5$ and $\kappa_{\exp} = 3$. In particular $\kappa_y < 0$ for all small enough $p$.
2. For every $p \in (0, 1]$, $y$ exhibits [tail risks](../../../../Probability/infinite-divisibility-regular-variation/normal-tail-comparisons/tail-ratio-and-tail-risk.md): $\log\Pr(y < -\tau\sigma)/\log\Phi(-\tau) \to 0$.

**Proof.**

1. Both components have second moment $\sigma^2$, so $E[y^2] = \sigma^2$ and $E[y^4] = (1-p)E_{\mathrm{uni}}[y^4] + pE_{\exp}[y^4]$. Dividing by $\sigma^4$ and subtracting $3 = 3(1-p) + 3p$ gives the mixture formula.
    - The uniform law on $[-\sqrt3\sigma, \sqrt3\sigma]$ has fourth moment $9\sigma^4/5$, so excess kurtosis $-6/5$.
    - The Laplace law with scale $b = \sigma/\sqrt2$ has fourth moment $24b^4 = 6\sigma^4$, so excess kurtosis $3$.



2. For $\tau > \sqrt3$, the uniform component puts no mass below $-\tau\sigma$. So

    $$\Pr(y < -\tau\sigma) = p\cdot\frac12e^{-\tau\sigma/b} = \frac p2e^{-\sqrt2\tau},$$

    and $\log\Pr(y < -\tau\sigma) = \log(p/2) - \sqrt2\tau$. Since $-\log\Phi(-\tau) \ge \tau^2/2$ for $\tau \ge 1$ (from $\Phi(-\tau) \le \varphi(\tau)/\tau$), the ratio is at most $\frac{\sqrt2\tau - \log(p/2)}{\tau^2/2} \to 0$. It is nonnegative for large $\tau$. ∎

## Depends on

- [Laplace distribution](../../../../Probability/distributions/continuous/laplace-distribution/laplace-measure.md)
- [Tail ratio and tail risk of a random variable](../../../../Probability/infinite-divisibility-regular-variation/normal-tail-comparisons/tail-ratio-and-tail-risk.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section II.A, Example 1 and equation (5). Pages 63–64.
