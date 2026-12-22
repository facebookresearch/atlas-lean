# Asymptotics of the contrastive loss: alignment and uniformity

As the number of negative samples grows, the normalized contrastive loss converges to an alignment term plus a uniformity term, and the uniformity term is minimized by encoders that spread features uniformly on the hypersphere.

**Theorem (Wang–Isola).** Let $p_{\mathrm{pos}}$ be a distribution of positive pairs $(x,y)$ with both marginals equal to $p_{\mathrm{data}}$, let $f:\mathcal X\to S^{m-1}$ be a measurable encoder to the unit sphere, $\tau>0$ a temperature, and for $M\ge1$ negatives $x_1^-,\dots,x_M^-$ i.i.d. from $p_{\mathrm{data}}$ define

$$
\mathcal L_{\mathrm{contr}}(f;\tau,M)=\mathbb E\Big[-\log\frac{e^{f(x)^\top f(y)/\tau}}{e^{f(x)^\top f(y)/\tau}+\sum_{i=1}^Me^{f(x_i^-)^\top f(x)/\tau}}\Big].
$$

Then

$$
\lim_{M\to\infty}\big(\mathcal L_{\mathrm{contr}}(f;\tau,M)-\log M\big)=-\frac1\tau\,\mathbb E_{(x,y)\sim p_{\mathrm{pos}}}\big[f(x)^\top f(y)\big]+\mathbb E_{x\sim p_{\mathrm{data}}}\Big[\log\mathbb E_{x^-\sim p_{\mathrm{data}}}e^{f(x^-)^\top f(x)/\tau}\Big].
$$

The first term is minimized iff $f$ is perfectly aligned ($f(x)=f(y)$ almost surely for positive pairs). If perfectly uniform encoders exist (the pushforward of $p_{\mathrm{data}}$ under $f$ equals the uniform measure $\sigma_{m-1}$ on the sphere), they form the exact minimizers of the second term.

## Expansion

Rewrite the loss as $-\frac1\tau f(x)^\top f(y)+\log\big(e^{f(x)^\top f(y)/\tau}+\sum_ie^{f(x_i^-)^\top f(x)/\tau}\big)$, subtract $\log M$, and apply the strong law of large numbers to the average of the bounded exponentials over negatives; boundedness of $f$ on the sphere justifies dominated convergence. For the minimization of the uniformity term, write it as a log-sum of a positive-definite kernel expectation and show, using rotation invariance and the positive definiteness of $e^{u^\top v/\tau}$ on the sphere, that the uniform measure minimizes $\mathbb E\log\mathbb E\,e^{\cdot}$ among pushforwards.

## Depends on

None.

## Proof depends on

- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)

## Sources

- T. Wang and P. Isola, *Understanding contrastive representation learning through alignment and uniformity on the hypersphere*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119 (2020), Theorem 1. [https://proceedings.mlr.press/v119/wang20k.html](https://proceedings.mlr.press/v119/wang20k.html)
