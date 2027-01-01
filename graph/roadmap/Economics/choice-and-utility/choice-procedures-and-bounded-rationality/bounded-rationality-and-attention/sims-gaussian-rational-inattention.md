# Sims Gaussian rational inattention

With a Gaussian state, quadratic loss and a channel-capacity limit on mutual information, the best a rationally inattentive agent can do is shrink the variance by the factor $e^{-2\kappa}$, using a Gaussian signal.

**Setting.** The state is $X\sim N(m,\sigma^2)$ with $\sigma^2>0$. The agent picks a signal $Y$ jointly distributed with $X$ and a measurable action rule $a(Y)$, subject to $I(X;Y)\le\kappa$ for a capacity $\kappa\ge0$ in nats, and incurs loss $\mathbb{E}[(X-a(Y))^2]$.

**Theorem (Sims 2003).** The minimal expected loss equals

$$
\sigma^2e^{-2\kappa}.
$$

For $\kappa>0$ it is attained by $Y=X+\eta$ with $\eta\sim N(0,\sigma_\eta^2)$ independent of $X$, $\sigma_\eta^2=\sigma^2/(e^{2\kappa}-1)$, and $a(Y)=\mathbb{E}[X\mid Y]$; then $\operatorname{Var}(X\mid Y)=\sigma^2e^{-2\kappa}$. For $\kappa=0$ the signal is uninformative and $a\equiv m$.

**Proof sketch.** Let $D=\mathbb{E}[(X-a(Y))^2]$. By data processing and maximal entropy of the Gaussian,

$$
\kappa\ge I(X;a(Y))\ge h(X)-h(X-a(Y))\ge\tfrac12\ln(2\pi e\sigma^2)-\tfrac12\ln(2\pi eD),
$$

so $D\ge\sigma^2e^{-2\kappa}$. For the Gaussian channel $I(X;Y)=\frac12\ln(1+\sigma^2/\sigma_\eta^2)=\kappa$ and the posterior variance is $\sigma^2\sigma_\eta^2/(\sigma^2+\sigma_\eta^2)=\sigma^2e^{-2\kappa}$.

## Depends on

- [Mutual-information attention cost](mutual-information-attention-cost.md)

## Proof depends on

None.

## Sources

- [Implications of rational inattention](https://doi.org/10.1016/s0304-3932(03)00029-1) — Sims, C. A. (2003), Journal of Monetary Economics 50, 665–690.
