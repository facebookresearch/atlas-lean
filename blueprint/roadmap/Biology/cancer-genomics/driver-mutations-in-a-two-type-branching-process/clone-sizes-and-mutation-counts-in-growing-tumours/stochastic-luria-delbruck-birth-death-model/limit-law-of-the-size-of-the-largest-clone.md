# Limit law of the size of the largest clone

This page looks at the size of the largest mutant clone in a growing tumour at the first time the population reaches size $n$. It takes the limit where the population is large and the mutation rate is small, and asks for the distribution function of that size in the limit.

**Setting.** The two-type birth–death model of [the growth-rate trichotomy](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md): supercritical wildtype growth with fitness $\lambda_A > 0$, mutation intensity $\nu A(t)$, where $A(t)$ is the number of wildtype cells at time $t$, and independent mutant clones $Y_i$ with birth and death rates $\alpha_B, \beta_B$. Here $Y_i(t)$ is the size at age $t$ of the clone started by the $i$-th mutation, with $Y_i(0) = 1$. Consider the **large population–small mutation limit**: mutation rates $\nu_n$ with $n\nu_n \to \theta \in (0,\infty)$, observed at $\rho_n$, the first time the wildtype (or, equivalently in the limit, the total) population reaches $n$, conditioned on $\rho_n < \infty$, as $n \to \infty$.

**Largest clone.** In the model with mutation rate $\nu_n$, let $K^{(n)}(t)$ be the number of mutations up to time $t$ and $T_i^{(n)}$ the time of the $i$-th mutation. The size of the largest clone at time $t$ is $M^{(n)}(t) = \max_{1 \le i \le K^{(n)}(t)} Y_i(t - T_i^{(n)})$. The clone ages $\xi_1, \xi_2, \dots$ are i.i.d. exponential random variables with rate $\lambda_A$, independent of the $Y_i$. The age $\xi_i$ is the age of a randomly selected clone, and $Y_i(\xi_i)$ is its size. With $K^* \sim \mathrm{Poisson}(\theta/\lambda_A)$ independent of the $\xi_i$ and the $Y_i$, the largest clone in the limit is $M^* = \max_{1 \le i \le K^*} Y_i(\xi_i)$, the limit in distribution of $M^{(n)}(\rho_n)$. Here $k$ is a non-negative integer.

**Proposition.** In the large population–small mutation limit, the largest clone $M^*$ satisfies $\mathbb{P}[M^* \le k] = \exp\!\big(-\frac{\theta}{\lambda_A}\mathbb{P}[Y_i(\xi_i) > k]\big)$.

## Depends on

- [Growth-rate trichotomy for mutants in the two-type birth–death model](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md)

## Proof depends on

- [Poisson limit of the mutation times](poisson-limit-of-the-mutation-times.md)

## Expansion

The maximum follows from Poisson thinning.

## Sources

- David Cheek and Tibor Antal, "Mutation frequencies in a birth–death branching process", arXiv:1710.09783 (2017), Section 4, Proposition 4.6 (Size of largest clone), <https://doi.org/10.48550/arXiv.1710.09783>. Published version: The Annals of Applied Probability 28 (2018) 3922–3947, <https://doi.org/10.1214/18-aap1413>.
