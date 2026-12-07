# Bias-correction decomposition and asymptotic variance of time-averaged unbiased MCMC

The time-averaged unbiased estimator $H_{k:m}(X, Y)$ splits into the standard MCMC ergodic average over $[k, m]$ plus a weighted coupling correction whose variance vanishes faster than $(m - k + 1)^{-1}$ as $m$ grows, matching the standard MCMC asymptotic variance.

Under the hypotheses of the exact telescoping theorem for a lag-$1$ faithful coupling $(X_t, Y_{t-1})$ and integers $0 \le k \le m$, the time-averaged estimator $H_{k:m}(X, Y) = \frac{1}{m - k + 1} \sum_{\ell=k}^m H_\ell(X, Y)$ admits the exact decomposition

$$
H_{k:m}(X, Y) = \underbrace{\frac{1}{m - k + 1} \sum_{\ell=k}^{m} h(X_\ell)}_{\mathrm{MCMC}_{k:m}} + \underbrace{\sum_{t=k+1}^{\tau - 1} \min\left(1, \frac{t - k}{m - k + 1}\right) \bigl(h(X_t) - h(Y_{t-1})\bigr)}_{\mathrm{BC}_{k:m}}.
$$

Here $\mathrm{BC}_{k:m} = 0$ on the event $\{\tau \le k + 1\}$. Define the ordinary MCMC mean squared error $\operatorname{MSE}_{k:m} := \mathbb{E}\bigl[(\mathrm{MCMC}_{k:m} - \pi(h))^2\bigr]$. Under $\sup_{t \ge 0} \mathbb{E}[|h(X_t)|^{2+\eta}] < \infty$ ($\eta > 0$) and geometric meeting-time tails $\mathbb{P}(\tau > t) \le C \delta^t$ (which ensure $\|\sum_{t=k+1}^{\tau - 1} (t - k)(h(X_t) - h(Y_{t-1}))\|_{L^2} < \infty$), if the marginal chain satisfies $(m - k + 1) \operatorname{MSE}_{k:m} \to v(P, h)$ for fixed $k \ge 0$ as $m \to \infty$ with finite asymptotic variance $v(P, h)$, then

$$
\lim_{m \to \infty} (m - k + 1) \operatorname{Var}\bigl(H_{k:m}(X, Y)\bigr) = v(P, h),
$$

so the variance overhead of debiasing vanishes asymptotically as $m \to \infty$.

## Proof sketch

Interchange the outer sum over $\ell \in \{k, \dots, m\}$ with the inner sum over $t \in \{\ell + 1, \dots, \tau - 1\}$: each index $t \ge k + 1$ appears for all $\ell \in \{k, \dots, \min(m, t - 1)\}$, a total of $\min(m - k + 1, t - k)$ times, yielding the weight $\min(1, (t - k)/(m - k + 1))$. Under geometric meeting-time tails and the uniform $(2+\eta)$-moment bound, $\|\mathrm{BC}_{k:m}\|_{L^2} \le (m - k + 1)^{-1} \|\sum_{t=k+1}^{\tau-1} (t - k)(h(X_t) - h(Y_{t-1}))\|_{L^2} = O((m - k + 1)^{-1})$, so $\sqrt{m - k + 1} \, \mathrm{BC}_{k:m} \to 0$ in $L^2$. By the Cauchy–Schwarz inequality on $\operatorname{Var}(H_{k:m}) = \operatorname{MSE}_{k:m} + 2 \mathbb{E}[(\mathrm{MCMC}_{k:m} - \pi(h))\mathrm{BC}_{k:m}] + \mathbb{E}[\mathrm{BC}_{k:m}^2]$, $(m - k + 1) \operatorname{Var}(H_{k:m}) \to v(P, h)$.

## Depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](exact-telescoping-and-zero-burn-in-bias.md)

## Proof depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](exact-telescoping-and-zero-burn-in-bias.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.1 and §3.1–§3.2, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
