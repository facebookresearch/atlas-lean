# Monte Carlo estimator of a canonical average

The plain Monte Carlo estimator approximates an equilibrium average by the mean of an observable over $N$ independent samples from the equilibrium distribution. This page fixes the estimator and records its mean, variance and consistency, with the potential energy of a classical harmonic oscillator as the example.

Let $\mu$ be a probability measure on a measurable space $\Omega$, $f : \Omega \to \mathbb{R}$ with $f \in L^2(\mu)$, $I = \int f \, d\mu$ and $\sigma^2 = \int (f - I)^2 \, d\mu$. Let $X_1, X_2, \dots$ be independent random variables with law $\mu$. The Monte Carlo estimator with $N \ge 1$ samples is

$$
\hat I_N = \frac1N \sum_{k=1}^{N} f(X_k) .
$$

1. $\mathbb E \hat I_N = I$ and $\operatorname{Var} \hat I_N = \sigma^2 / N$.
2. For every $\varepsilon > 0$, $\Pr(|\hat I_N - I| \ge \varepsilon) \le \sigma^2 / (N \varepsilon^2)$.
3. $\hat I_N \to I$ almost surely as $N \to \infty$ (this needs only $f \in L^1(\mu)$).

Example. For a one-dimensional harmonic oscillator with spring constant $\kappa > 0$ at temperature $T > 0$, the canonical distribution of the position is Gaussian with mean $0$ and variance $s^2 = k_B T / \kappa$. For the potential energy $f(x) = \kappa x^2 / 2$ one has $I = k_B T / 2$ and $\sigma^2 = (k_B T)^2 / 2$, so the standard deviation of $\hat I_N$ is $\sqrt{2/N}$ times $I$.

The estimator assumes exact independent samples from $\mu$. Samples produced by a Markov chain, as in the Metropolis algorithm, are correlated, and their averages need an ergodic theorem for the chain and a variance that includes autocorrelations.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1: linearity of expectation, and additivity of variance for independent summands. Part 2: Chebyshev's inequality applied to part 1. Part 3: the strong law of large numbers for independent identically distributed integrable variables (Etemadi's form needs only pairwise independence). The example: $\mathbb E X^2 = s^2$ and $\mathbb E X^4 = 3 s^4$ for a centered Gaussian, so $\operatorname{Var} X^2 = 2 s^4$ and $\sigma^2 = \kappa^2 s^4 / 2 = (k_B T)^2 / 2$, while $I = \kappa s^2 / 2 = k_B T / 2$.

## Sources

- N. Metropolis and S. Ulam, "The Monte Carlo Method", *Journal of the American Statistical Association* 44 (1949), 335–341. [doi:10.1080/01621459.1949.10483310](https://doi.org/10.1080/01621459.1949.10483310)
