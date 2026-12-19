# Andrews-Soares generalized moment selection

Andrews and Soares showed that confidence sets for parameters defined by moment inequalities, built by inverting tests whose critical values first discard clearly slack inequalities, are uniformly asymptotically valid and more powerful than plug-in asymptotic tests.

**Setting.** Data $W_1,\dots,W_n$ independent and identically distributed with law $F$; moment functions $m_j(W,\theta)$ with $\mathbb{E}_Fm_j\ge 0$ for $j\le p$ and $\mathbb{E}_Fm_j=0$ for $p<j\le p+v$. Let $\bar m_{n,j}(\theta)$ be sample means, $\hat\sigma_{n,j}(\theta)$ standard deviations, $\hat\Omega_n(\theta)$ the sample correlation matrix, and $T_n(\theta)=S(\sqrt n\bar m_n(\theta),\hat\Sigma_n(\theta))$ for a test function $S$ such as $\sum_{j\le p}[\sqrt n\bar m_{n,j}/\hat\sigma_{n,j}]_-^2+\sum_{j>p}(\sqrt n\bar m_{n,j}/\hat\sigma_{n,j})^2$. Take $S$ to be the displayed sum-of-squares statistic, with the negative-part function set to zero for coordinates shifted to $+\infty$, or impose the test-function and moment-selection assumptions of Andrews and Soares (2010). The class $\mathcal F$ consists of null pairs $(\theta,F)$ with all marginal variances strictly positive and finite and a common finite bound on the $2+\delta$ moments of the centered standardized moments. Set $\varphi_j=0$ for equality coordinates.

**Theorem (Andrews and Soares 2010).** Let $\xi_{n,j}=\kappa_n^{-1}\sqrt n\bar m_{n,j}(\theta)/\hat\sigma_{n,j}(\theta)$ with $\kappa_n\to\infty$, $\kappa_n/\sqrt n\to 0$, set $\varphi_j=\infty$ if $\xi_{n,j}>1$ and $0$ otherwise for $j\le p$, and let $\hat c_n(\theta)$ be the $1-\alpha$ quantile of $S(\hat\Omega_n^{1/2}Z+\varphi,\hat\Omega_n)$ with $Z\sim\mathcal N(0,I)$, plus an arbitrarily small constant $\eta>0$. Then

$$
\liminf_{n\to\infty}\ \inf_{(\theta,F)\in\mathcal F}\Pr_F\big(T_n(\theta)\le\hat c_n(\theta)\big)\ge 1-\alpha.
$$

Against $n^{-1/2}$-local alternatives, the generalized moment selection test has asymptotic power at least that of the plug-in asymptotic test, strictly greater for some alternatives, and under mild conditions on the subsample size at least that of subsampling tests.

## Expansion

- Represent the limit of $T_n$ along drifting sequences with slackness vector $\sqrt n\,\mathbb{E}m/\sigma$.
- Show the selection rule never retains more slackness than the drifting sequence allows, so the critical value is asymptotically conservative uniformly.
- Compare local power with plug-in and subsampling critical values through their limiting slackness treatment.

## Depends on

- [Identified set and sharpness](identified-set-and-sharp-bounds.md)
- [Conditional moment inequality models and instrument functions](../../moment-inequality-inference/conditional-moment-inequalities/conditional-moment-inequality-model.md)

## Proof depends on

None.

## Sources

- [D. W. K. Andrews and G. Soares, Inference for Parameters Defined by Moment Inequalities Using Generalized Moment Selection, Econometrica 78 (2010), 119-157](https://doi.org/10.3982/ecta7502)
