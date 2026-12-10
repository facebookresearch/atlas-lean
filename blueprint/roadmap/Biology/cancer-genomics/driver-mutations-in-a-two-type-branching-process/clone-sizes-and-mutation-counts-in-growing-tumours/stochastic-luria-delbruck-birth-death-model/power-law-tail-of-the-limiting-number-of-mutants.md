# Power-law tail of the limiting number of mutants

This page looks at the limiting number of mutant cells in a growing tumour at the first time the population reaches size $n$, when the population is large and the mutation rate is small. It asks how fast the probability that this number equals $k$ decays as $k$ grows.

**Setting.** The two-type birth–death model of [the growth-rate trichotomy](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md): supercritical wildtype growth with fitness $\lambda_A > 0$, mutation intensity $\nu A(t)$, and independent mutant clones $Y_i$ with birth and death rates $\alpha_B, \beta_B$, $\lambda_B = \alpha_B - \beta_B$ and $q_B = \beta_B/\alpha_B$. Here $A(t)$ is the number of wildtype cells at time $t$, and $Y_i(t)$ is the size at age $t$ of the clone started by the $i$-th mutation, with $Y_i(0) = 1$. Consider the **large population–small mutation limit**: mutation rates $\nu_n$ with $n\nu_n \to \theta \in (0,\infty)$, observed at $\rho_n$, the first time the wildtype (or, equivalently in the limit, the total) population reaches $n$.

**The limiting number of mutants.** As in [Compound Poisson limit of the number of mutants](compound-poisson-limit-of-the-number-of-mutants.md), the number of mutants at $\rho_n$, conditioned on $\rho_n < \infty$, converges in distribution to $B^* = \sum_{i=1}^{K^*}Y_i(\xi_i)$. Here $K^* \sim \mathrm{Poisson}(\theta/\lambda_A)$, and the clone ages $\xi_i$ are i.i.d. exponential random variables with rate $\lambda_A$, independent of the $Y_i$ and of $K^*$. $\mathbb{P}[B^* = k]$ is the probability that $B^*$ equals the non-negative integer $k$, and $\Gamma$ is the gamma function.

**Proposition.** For $\lambda_B > 0$ the tails are power laws:

$$\lim_{k\to\infty} k^{1+\lambda_A/\lambda_B}\,\mathbb{P}[B^* = k] = \frac{\theta}{\lambda_B}(1-q_B)^{1-\lambda_A/\lambda_B}\,\Gamma\Big(1 + \frac{\lambda_A}{\lambda_B}\Big).$$

## Depends on

- [Growth-rate trichotomy for mutants in the two-type birth–death model](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md)
- [Compound Poisson limit of the number of mutants](compound-poisson-limit-of-the-number-of-mutants.md)

## Proof depends on

- [Compound Poisson limit of the number of mutants](compound-poisson-limit-of-the-number-of-mutants.md)

## Expansion

The singularity of the hypergeometric clone-size generating function $r(z)$ at $z = 1$ produces the power-law exponent $1 + \lambda_A/\lambda_B$.

## Sources

- David Cheek and Tibor Antal, "Mutation frequencies in a birth–death branching process", arXiv:1710.09783 (2017), Section 4, Remark 4.4, <https://doi.org/10.48550/arXiv.1710.09783>. Published version: The Annals of Applied Probability 28 (2018) 3922–3947, <https://doi.org/10.1214/18-aap1413>.
