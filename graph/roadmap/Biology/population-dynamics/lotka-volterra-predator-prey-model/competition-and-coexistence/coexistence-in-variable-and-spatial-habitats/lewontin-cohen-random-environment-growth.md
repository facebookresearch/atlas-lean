# Lewontin-Cohen theorem on population growth in a randomly varying environment

In a randomly varying environment the expected population size can grow without bound while almost every population tends to extinction; long-run growth is governed by the mean logarithmic growth rate.

Let $N_{t+1} = \lambda_tN_t$ with $N_0 > 0$ and $\lambda_0, \lambda_1, \dots$ i.i.d. positive random variables with $\mathbb{E}|\ln\lambda_0| < \infty$ and $\mathbb{E}\lambda_0 < \infty$.

**Theorem (Lewontin and Cohen, 1969).** Then $\mathbb{E}N_t = N_0(\mathbb{E}\lambda_0)^t$ and $t^{-1}\ln N_t \to \mathbb{E}\ln\lambda_0$ almost surely. Consequently, if $\mathbb{E}\ln\lambda_0 < 0 < \ln\mathbb{E}\lambda_0$, then

$$
\lim_{t \to \infty}\mathbb{E}N_t = \infty \quad \text{while} \quad \lim_{t \to \infty}N_t = 0 \ \text{almost surely},
$$

an asymptotic extinction ($N_t > 0$ for every finite $t$). If $\mathbb{E}\ln\lambda_0 > 0$ then $N_t \to \infty$ almost surely; the case $\mathbb{E}\ln\lambda_0 = 0$ is not classified here. The window can occur: by strict Jensen, $\mathbb{E}\ln\lambda_0 < \ln\mathbb{E}\lambda_0$ whenever $\lambda_0$ is not almost surely constant, so for every such $\lambda_0$ the rescaled factors $c\lambda_0$ satisfy $\mathbb{E}\ln(c\lambda_0) < 0 < \ln\mathbb{E}(c\lambda_0)$ for all $c$ with $-\ln\mathbb{E}\lambda_0 < \ln c < -\mathbb{E}\ln\lambda_0$, a nonempty interval. A given environment need not lie in the window (equiprobable factors $2$ and $3$ give both means positive).

## Depends on

None.

## Proof depends on

- [Strong law of large numbers](../../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Strict Jensen inequality for the moment-generating function](../../../../../Probability/moments/moments-and-moment-generating-functions/exp-mul-integral-lt-mgf.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multiplicative random growth and the moments of N_t by independence.
2. Strong law of large numbers for ln N_t.
3. Divergence of the mean with almost-sure asymptotic extinction, and the nonempty window via strict Jensen and rescaling.

## Sources

- [R. C. Lewontin and D. Cohen, *On population growth in a randomly varying environment*, Proc. Natl. Acad. Sci. USA 62 (1969), 1056-1060](https://doi.org/10.1073/pnas.62.4.1056)
