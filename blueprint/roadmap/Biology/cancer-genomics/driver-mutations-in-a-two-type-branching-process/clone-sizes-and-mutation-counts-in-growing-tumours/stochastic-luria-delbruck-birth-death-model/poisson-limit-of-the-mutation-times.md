# Poisson limit of the mutation times

This page looks at the times when mutations occur in a growing tumour. It measures them from the first time the population reaches size $n$, in a limit where the population is large and the mutation rate is small. It asks which random process the recentered mutation times follow in that limit.

**Setting.** The two-type birth–death model of [the growth-rate trichotomy](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md): supercritical wildtype growth with fitness $\lambda_A > 0$ and mutation intensity $\nu A(t)$, where $A(t)$ is the number of wildtype cells at time $t$. Consider the **large population–small mutation limit**: mutation rates $\nu_n$ with $n\nu_n \to \theta \in (0,\infty)$, observed at $\rho_n$, the first time the wildtype (or, equivalently in the limit, the total) population reaches $n$. Write $K^{(n)}(t)$ for the mutation counting process, the number of mutations up to time $t$ in the model with mutation rate $\nu_n$. For the limit process $K^*$ below, $T_1^* = \inf\{t \in \mathbb{R} : K^*(t) = 1\}$ is its first point, the limiting first mutation time, and $P$ denotes probability.

**Theorem.** Conditioned on $\rho_n < \infty$, the mutation counting process recentered at $\rho_n$ converges in finite-dimensional distributions,

$$K^{(n)}(\rho_n + t) \to K^*(t),$$

where $K^*$ is a Poisson process on $\mathbb{R}$ with intensity $\theta e^{\lambda_A t}$. In particular the first mutation time satisfies $P(T_1^* \ge t) = \exp\!\big(-\tfrac{\theta}{\lambda_A}e^{\lambda_A t}\big)$, a Gumbel law.

## Depends on

- [Growth-rate trichotomy for mutants in the two-type birth–death model](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md)

## Proof depends on

None.

## Expansion

On survival, $A(\rho_n + t) \approx n e^{\lambda_A t}$, so the mutation intensity $\nu_n A(\rho_n + t)$ tends to $\theta e^{\lambda_A t}$ uniformly on half-lines with an integrable bound; dominated convergence yields the Poisson limit.

## Sources

- David Cheek and Tibor Antal, "Mutation frequencies in a birth–death branching process", arXiv:1710.09783 (2017), Section 4, Theorem 4.2 (Mutations times) and the Gumbel law stated directly after it, <https://doi.org/10.48550/arXiv.1710.09783>. Published version: The Annals of Applied Probability 28 (2018) 3922–3947, <https://doi.org/10.1214/18-aap1413>.
