# Embedding predictors of uncovered probability

This page describes the Embedding algorithm. The algorithm attaches further draws from an urn to the points of an independently simulated Poisson process. The page asks what the arrival time of the $r$-th draw with an unsampled colour tells about the uncovered probability: point predictors for it and for its logarithm, and prediction intervals.

**Setting.** An environment is an urn with countably many colours (species), colour $i$ having relative abundance $p_i > 0$, $\sum_i p_i = 1$; balls are drawn independently with replacement. After a first sample, let $C$ be the set of colours already observed and $\theta = \sum_{i \notin C} p_i$ the **uncovered probability**, the fraction of the environment belonging to unsampled colours. Assume that some colour lies outside $C$, so $\theta > 0$. For a predetermined sample size, unbiased prediction of $\theta$ is impossible except for a known number of equally abundant colours ([Impossibility of unbiased fixed-size prediction](impossibility-of-unbiased-fixed-size-prediction.md)), so the construction below uses a random sample size.

**Embedding construction.** Fix an integer $r \ge 1$. Conditionally on the first sample, keep drawing until $r \ge 1$ balls with colours outside $C$ have been observed, and attach the draws, in order, to the points of an independently simulated homogeneous Poisson process of rate $1$ on $[0, \infty)$. Let $T$ be the arrival time of the $r$-th point that carries a colour outside $C$. Here $\psi$ is the digamma function, $\psi(r) = \Gamma'(r)/\Gamma(r)$, with $\psi(1) = -\gamma_{\mathrm{Euler}}$, where $\gamma_{\mathrm{Euler}}$ is Euler's constant. $\psi'$ is the derivative of $\psi$. $\Gamma(r,1)$ is a Gamma random variable with shape $r$ and rate $1$, and $\alpha \in (0,1)$.

**Theorem.** By Poisson thinning, the points carrying colours outside $C$ form a homogeneous Poisson process of rate $\theta$, independent of the others, so the arrival time $T$ of the $r$-th such point is $\mathrm{Gamma}(r, \theta)$: $P(T \in dt \mid C) = \frac{\theta^r t^{r-1} e^{-\theta t}}{(r-1)!}\,dt$ for $t > 0$. Hence $(r-1)/T$ is an unbiased predictor of $\theta$ for $r \ge 2$, the uniformly minimum variance unbiased one based on the $r$ exponential spacings, with variance $\theta^2/(r-2)$ for $r \ge 3$; $\psi(r) - \log T$ is unbiased for $\log\theta$, with variance $\psi'(r)$; and for constants $0 \le a < b$ with $P(a \le \Gamma(r,1) \le b) = 1-\alpha$, the interval $[a/T, b/T]$ contains $\theta$ with exact probability $1 - \alpha$, conditionally on $C$. All predictors are strongly consistent as $r \to \infty$.

## Depends on

- [Thinning](../../../../../Probability/point-processes/poisson-processes/thinning-2.md)

## Proof depends on

- [Thinning](../../../../../Probability/point-processes/poisson-processes/thinning-2.md)

## Expansion

The auxiliary Poisson clock is simulated independently of the urn and removes the multinomial dependence between the counts of different colours exactly, not asymptotically, so no assumption on how the data were collected is needed. Repeating the procedure along a long sample gives sequential predictions of coverage at increasing depth, and in simulated environments, an urn matching a human-gut microbiota and an exponential rank-abundance urn (a human-hand sample was also analyzed), these predictions were markedly more accurate than sequential Robbins-type estimates, whose errors persist from one depth to the next. Prediction intervals for $\theta$ can exclude zero, unlike singleton-based bounds when no singletons are seen.

## Sources

- M. E. Lladser, R. Gouet, J. Reeder, "Extrapolation of urn models via poissonization: accurate measurements of the microbial unknown", PLoS ONE 6(6): e21105 (2011), Theorem 2 and the Embedding algorithm (Table 1), <https://doi.org/10.1371/journal.pone.0021105>, PMCID PMC3125174.
