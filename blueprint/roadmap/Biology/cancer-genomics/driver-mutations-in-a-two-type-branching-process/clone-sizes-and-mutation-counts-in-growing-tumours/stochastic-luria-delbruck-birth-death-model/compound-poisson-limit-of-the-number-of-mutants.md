# Compound Poisson limit of the number of mutants

This page looks at the total number of mutant cells in a growing tumour at the first time the population reaches size $n$, when the population is large and the mutation rate is small. It asks for the limit law of this number and for its generating function.

**Setting.** The two-type birth–death model of [the growth-rate trichotomy](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md): supercritical wildtype growth with fitness $\lambda_A > 0$, mutation intensity $\nu A(t)$, and independent mutant clones $Y_i$ with birth and death rates $\alpha_B, \beta_B$, $\lambda_B = \alpha_B - \beta_B$ and $q_B = \beta_B/\alpha_B$. Here $A(t)$ is the number of wildtype cells at time $t$, and $Y_i(t)$ is the size at age $t$ of the clone started by the $i$-th mutation, with $Y_i(0) = 1$. Consider the **large population–small mutation limit**: mutation rates $\nu_n$ with $n\nu_n \to \theta \in (0,\infty)$, observed at $\rho_n$, the first time the wildtype (or, equivalently in the limit, the total) population reaches $n$. Write $B^{(n)}(t)$ for the mutant process, the total number of mutant cells at time $t$ in the model with mutation rate $\nu_n$.

**Limit objects.** $K^*$ is the Poisson process on $\mathbb{R}$ with intensity $\theta e^{\lambda_A t}$ of [Poisson limit of the mutation times](poisson-limit-of-the-mutation-times.md), the limit of the mutation counting process recentered at $\rho_n$. The clone ages $\xi_1, \xi_2, \dots$ are i.i.d. exponential random variables with rate $\lambda_A$ (mean $1/\lambda_A$), written $\mathrm{Exp}(\lambda_A)$. The age $\xi_i$ is the age of a randomly selected clone, and $Y_i(\xi_i)$ is the size of that clone. ${}_2F_1$ is Gauss's hypergeometric function, and $z$ is the variable of a probability generating function.

**Proposition.** Conditioned on $\rho_n < \infty$, the mutant process converges in finite-dimensional distributions,

$$B^{(n)}(\rho_n + t) \to B^*(t) := \sum_{i=1}^{K^*(t)} Y_i(t - T_i^*),$$

where $T_i^* = \inf\{t \in \mathbb{R} : K^*(t) = i\}$ and the clone processes $Y_i$ are independent of $K^*$. In particular $B^{(n)}(\rho_n) \to B^* = B^*(0) \overset{d}{=} \sum_{i=1}^{K^*}Y_i(\xi_i)$ in distribution, with $K^* = K^*(0) \sim \mathrm{Poisson}(\theta/\lambda_A)$ and i.i.d. clone ages $\xi_i \sim \mathrm{Exp}(\lambda_A)$ independent of the $Y_i$ and of $K^*$. Its generating function is

$$\mathbb{E}\big[z^{B^*}\big] = \exp\!\Big(\frac{\theta}{\lambda_A}\big(r(z) - 1\big)\Big), \qquad r(z) = \mathbb{E}\big[z^{Y_i(\xi_i)}\big] = \int_0^\infty \lambda_A e^{-\lambda_A t}\,\mathbb{E}\big[z^{Y_i(t)}\big]\,dt,$$

and for $\lambda_B > 0$ (so $q_B < 1$)

$$r(z) = 1 - (1-q_B)\,{}_2F_1\!\Big(1, \frac{\lambda_A}{\lambda_B}; 1 + \frac{\lambda_A}{\lambda_B}; \frac{q_B - z}{1-z}\Big).$$

For $\alpha_B = \lambda_A$, $\beta_B = 0$ this reduces to the Luria–Delbrück law $\mathbb{E}[z^{B^*}] = (1-z)^{\frac{\theta}{\lambda_A}(z^{-1}-1)}$.

The hypergeometric form of $r(z)$ needs the condition $\lambda_B > 0$. Otherwise it fails: $\lambda_A/\lambda_B$ is undefined for $\lambda_B = 0$, for $\lambda_B < 0$ the argument $(q_B - z)/(1-z)$ exceeds $1$ for real $z \in [0,1)$, and for $\lambda_A/\lambda_B \in \{-1,-2,\dots\}$ the lower parameter is a non-positive integer.

## Depends on

- [Growth-rate trichotomy for mutants in the two-type birth–death model](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md)
- [Poisson limit of the mutation times](poisson-limit-of-the-mutation-times.md)

## Proof depends on

- [Poisson limit of the mutation times](poisson-limit-of-the-mutation-times.md)

## Expansion

A Poisson point with intensity $\theta e^{\lambda_A t}$ on $(-\infty, 0]$ has total mass $\theta/\lambda_A$ and ages distributed as $\mathrm{Exp}(\lambda_A)$, hence the compound Poisson form. Averaging the birth–death generating function over an exponential age and substituting $s = e^{-\lambda_B t}$ gives the hypergeometric $r(z)$.

## Sources

- David Cheek and Tibor Antal, "Mutation frequencies in a birth–death branching process", arXiv:1710.09783 (2017), Section 4, Proposition 4.3 (Number of mutants) and the text after it, <https://doi.org/10.48550/arXiv.1710.09783>. Published version: The Annals of Applied Probability 28 (2018) 3922–3947, <https://doi.org/10.1214/18-aap1413>.
