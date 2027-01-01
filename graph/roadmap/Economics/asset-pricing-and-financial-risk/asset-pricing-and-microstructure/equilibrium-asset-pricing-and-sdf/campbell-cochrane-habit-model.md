# Campbell-Cochrane habit model with constant risk-free rate

With external habit and the Campbell-Cochrane sensitivity function for log surplus consumption, on the lower branch $s_t\le s_{\max}$ the log risk-free rate is constant and the bound on Sharpe ratios rises as consumption falls toward habit. Elsewhere the bound is constant and the rate varies.

**Setting.** Log consumption growth is i.i.d. normal: $\Delta c_{t+1}=g+v_{t+1}$ with $v_{t+1}\sim N(0,\sigma^2)$, $\sigma>0$. Surplus consumption is $S_t=(C_t-X_t)/C_t$ with external habit $X_t$ and $s_t=\log S_t$ evolves as

$$
s_{t+1}=(1-\phi)\bar s+\phi s_t+\lambda(s_t)v_{t+1},\qquad 0<\phi<1.
$$

Preferences give the [stochastic discount factor](stochastic-discount-factor.md) $M_{t+1}=\delta(S_{t+1}C_{t+1}/(S_tC_t))^{-\gamma}$ with $\delta\in(0,1)$ and $\gamma>0$. Let $\bar S=\sigma\sqrt{\gamma/(1-\phi)}$ with $\bar S<1$, $\bar s=\log\bar S$, $s_{\max}=\bar s+(1-\bar S^2)/2$, and

$$
\lambda(s)=\frac{1}{\bar S}\sqrt{1-2(s-\bar s)}-1\quad(s\le s_{\max}),\qquad \lambda(s)=0\quad(s>s_{\max}).
$$

**Theorem (Campbell and Cochrane 1999).** For $s_t\le s_{\max}$ the log risk-free rate $r^f_t=-\log E_t[M_{t+1}]$ is constant:

$$
r^f_t=-\log\delta+\gamma g-\frac{\gamma(1-\phi)}{2},
$$

The conditional upper bound on attainable Sharpe ratios is $\sqrt{e^{\gamma^2\sigma^2(1+\lambda(s_t))^2}-1}$, strictly decreasing in $s_t$ for $s_t\le s_{\max}$, constant above $s_{\max}$, and attained if the traded excess payoffs, centered at their conditional means, span the centered discount factor. At the deterministic steady-state point $s_t=s_{t+1}=\bar s$, equivalently $s_t=\bar s$ and $v_{t+1}=0$, the first-order response $\partial x_{t+1}/\partial c_{t+1}$ is zero, with $x=\log X$.

## Depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Proof depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Sources

- [Campbell and Cochrane, By force of habit: a consumption-based explanation of aggregate stock market behavior (1999)](https://doi.org/10.1086/250059)
