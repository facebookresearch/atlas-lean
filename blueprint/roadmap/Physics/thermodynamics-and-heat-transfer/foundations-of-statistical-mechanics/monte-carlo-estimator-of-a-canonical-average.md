# Monte Carlo estimator of a canonical average

The plain Monte Carlo estimator approximates an equilibrium average by the mean of an observable over $N$ independent samples from the equilibrium distribution. This page fixes the estimator and records its mean, variance and consistency, with the potential energy of a classical harmonic oscillator as the example.

Let $\mu$ be a probability measure on a measurable space $\Omega$, $f : \Omega \to \mathbb{R}$ with $f \in L^2(\mu)$, $I = \int f \, d\mu$ and $\sigma^2 = \int (f - I)^2 \, d\mu$. Let $X_1, X_2, \dots$ be independent random variables with law $\mu$. The Monte Carlo estimator with $N \ge 1$ samples is

$$
\hat I_N = \frac1N \sum_{k=1}^{N} f(X_k) .
$$

1. $\mathbb E \hat I_N = I$ and $\operatorname{Var} \hat I_N = \sigma^2 / N$.
2. For every $\varepsilon > 0$, $\Pr(|\hat I_N - I| \ge \varepsilon) \le \sigma^2 / (N \varepsilon^2)$.
3. $\hat I_N \to I$ almost surely as $N \to \infty$ (this needs only $f \in L^1(\mu)$).

Parts 1–3 are existing results applied to the independent, identically distributed variables $Y_k = f(X_k)$: part 1 is the [Expectation of a sample mean with a common mean](../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/integral-sample-mean.md) and the [Variance of the sample mean of i.i.d. samples](../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/variance-sample-mean-of-iid.md), part 2 is [Chebyshev's inequality](../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md) for $\hat I_N$, and part 3 is the [Strong law of large numbers from the ergodic theorem](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md), since the sequence $(X_k)$ has law $\mu^{\mathbb N}$. What this page adds is the estimator for an equilibrium average and the canonical-ensemble example.

Example. For a one-dimensional harmonic oscillator with spring constant $\kappa > 0$ at temperature $T > 0$, the canonical distribution of the position is Gaussian with mean $0$ and variance $s^2 = k_B T / \kappa$. For the potential energy $f(x) = \kappa x^2 / 2$ one has $I = k_B T / 2$ and $\sigma^2 = (k_B T)^2 / 2$, so the standard deviation of $\hat I_N$ is $\sqrt{2/N}$ times $I$.

The estimator assumes exact independent samples from $\mu$. Samples produced by a Markov chain, as in the Metropolis algorithm, are correlated, and their averages need an ergodic theorem for the chain and a variance that includes autocorrelations.

## Depends on

None.

## Proof depends on

- [Expectation of a sample mean with a common mean](../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/integral-sample-mean.md)
- [Variance of the sample mean of i.i.d. samples](../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/variance-sample-mean-of-iid.md)
- [Chebyshev's inequality](../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Strong law of large numbers from the ergodic theorem](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

## Expansion

Parts 1–3 instantiate the four linked pages with $Y_k = f(X_k)$, which are independent with common law the image of $\mu$ under $f$, mean $I$ and variance $\sigma^2$; independence and identical distribution pass from $X_k$ to $f(X_k)$ because $f$ is measurable. The example: $\mathbb E X^2 = s^2$ and $\mathbb E X^4 = 3 s^4$ for a centered Gaussian, so $\operatorname{Var} X^2 = 2 s^4$ and $\sigma^2 = \kappa^2 s^4 / 2 = (k_B T)^2 / 2$, while $I = \kappa s^2 / 2 = k_B T / 2$.

## Sources

- N. Metropolis and S. Ulam, "The Monte Carlo Method", *Journal of the American Statistical Association* 44 (1949), 335–341. [doi:10.1080/01621459.1949.10483310](https://doi.org/10.1080/01621459.1949.10483310)
