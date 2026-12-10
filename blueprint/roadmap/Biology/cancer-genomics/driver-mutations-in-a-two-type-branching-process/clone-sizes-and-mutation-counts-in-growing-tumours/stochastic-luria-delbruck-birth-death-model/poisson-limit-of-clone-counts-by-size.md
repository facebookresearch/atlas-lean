# Poisson limit of clone counts by size

This page looks at how many mutant clones in a growing tumour have a size in a given set, at the first time the population reaches size $n$. It takes the limit where the population is large and the mutation rate is small, and asks for the limit law of this count.

**Setting.** The two-type birth–death model of [the growth-rate trichotomy](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md): supercritical wildtype growth with fitness $\lambda_A > 0$, mutation intensity $\nu A(t)$, where $A(t)$ is the number of wildtype cells at time $t$, and independent mutant clones $Y_i$ with birth and death rates $\alpha_B, \beta_B$. Here $Y_i(t)$ is the size at age $t$ of the clone started by the $i$-th mutation, with $Y_i(0) = 1$. Consider the **large population–small mutation limit**: mutation rates $\nu_n$ with $n\nu_n \to \theta \in (0,\infty)$, observed at $\rho_n$, the first time the wildtype (or, equivalently in the limit, the total) population reaches $n$, conditioned on $\rho_n < \infty$, as $n \to \infty$.

**Clone counts.** Let $I$ be a set of non-negative integers. In the model with mutation rate $\nu_n$, let $K^{(n)}(t)$ be the number of mutations up to time $t$ and $T_i^{(n)}$ the time of the $i$-th mutation. The number of clones with size in $I$ at time $t$ is $C_I^{(n)}(t) = \#\{i \le K^{(n)}(t) : Y_i(t - T_i^{(n)}) \in I\}$, and the statement concerns $C_I^{(n)}(\rho_n)$. The clone ages $\xi_1, \xi_2, \dots$ are i.i.d. exponential random variables with rate $\lambda_A$, independent of the $Y_i$. The age $\xi_i$ is the age of a randomly selected clone, and $Y_i(\xi_i)$ is its size. $\mathrm{Poisson}(m)$ is the Poisson law with mean $m$.

**Proposition.** The number of clones with size in a set $I$ converges to a $\mathrm{Poisson}\big(\frac{\theta}{\lambda_A}\mathbb{P}[Y_i(\xi_i) \in I]\big)$ variable.

## Depends on

- [Growth-rate trichotomy for mutants in the two-type birth–death model](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md)

## Proof depends on

- [Poisson limit of the mutation times](poisson-limit-of-the-mutation-times.md)

## Expansion

Clone counts follow from Poisson thinning.

## Sources

- David Cheek and Tibor Antal, "Mutation frequencies in a birth–death branching process", arXiv:1710.09783 (2017), Section 4, Proposition 4.5 (Number of clones of a given size), <https://doi.org/10.48550/arXiv.1710.09783>. Published version: The Annals of Applied Probability 28 (2018) 3922–3947, <https://doi.org/10.1214/18-aap1413>.
