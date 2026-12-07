# Poisson limit of mutation times and clone sizes in a growing tumour

**Setting.** The two-type birth–death model of [the growth-rate trichotomy](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md): supercritical wildtype growth with fitness $\lambda_A > 0$, mutation intensity $\nu A(t)$, and independent mutant clones $Y_i$ with birth and death rates $\alpha_B, \beta_B$, $\lambda_B = \alpha_B - \beta_B$ and $q_B = \beta_B/\alpha_B$. Consider the **large population–small mutation limit**: mutation rates $\nu_n$ with $n\nu_n \to \theta \in (0,\infty)$, observed at $\rho_n$, the first time the wildtype (or, equivalently in the limit, the total) population reaches $n$.

**Theorem (mutation times).** Conditioned on $\rho_n < \infty$, the mutation counting process recentered at $\rho_n$ converges in finite-dimensional distributions,

$$K^{(n)}(\rho_n + t) \to K^*(t),$$

where $K^*$ is a Poisson process on $\mathbb{R}$ with intensity $\theta e^{\lambda_A t}$. In particular the first mutation time satisfies $P(T_1^* \ge t) = \exp\!\big(-\tfrac{\theta}{\lambda_A}e^{\lambda_A t}\big)$, a Gumbel law.

**Proposition (number of mutants).** Conditioned on $\rho_n < \infty$, the mutant process converges in finite-dimensional distributions,

$$B^{(n)}(\rho_n + t) \to B^*(t) := \sum_{i=1}^{K^*(t)} Y_i(t - T_i^*),$$

where $T_i^* = \inf\{t \in \mathbb{R} : K^*(t) = i\}$ and the clone processes $Y_i$ are independent of $K^*$. In particular $B^{(n)}(\rho_n) \to B^* = B^*(0) \overset{d}{=} \sum_{i=1}^{K^*}Y_i(\xi_i)$ in distribution, with $K^* = K^*(0) \sim \mathrm{Poisson}(\theta/\lambda_A)$ and i.i.d. clone ages $\xi_i \sim \mathrm{Exp}(\lambda_A)$ independent of the $Y_i$ and of $K^*$. Its generating function is

$$\mathbb{E}\big[z^{B^*}\big] = \exp\!\Big(\frac{\theta}{\lambda_A}\big(r(z) - 1\big)\Big), \qquad r(z) = \mathbb{E}\big[z^{Y_i(\xi_i)}\big] = \int_0^\infty \lambda_A e^{-\lambda_A t}\,\mathbb{E}\big[z^{Y_i(t)}\big]\,dt,$$

and for $\lambda_B > 0$ (so $q_B < 1$)

$$r(z) = 1 - (1-q_B)\,{}_2F_1\!\Big(1, \frac{\lambda_A}{\lambda_B}; 1 + \frac{\lambda_A}{\lambda_B}; \frac{q_B - z}{1-z}\Big).$$

The source states this hypergeometric form without a sign condition on $\lambda_B$, but it fails otherwise: $\lambda_A/\lambda_B$ is undefined for $\lambda_B = 0$, for $\lambda_B < 0$ the argument $(q_B - z)/(1-z)$ exceeds $1$ for real $z \in [0,1)$, and for $\lambda_A/\lambda_B \in \{-1,-2,\dots\}$ the lower parameter is a non-positive integer.

For $\alpha_B = \lambda_A$, $\beta_B = 0$ this reduces to the Luria–Delbrück law $\mathbb{E}[z^{B^*}] = (1-z)^{\frac{\theta}{\lambda_A}(z^{-1}-1)}$. For $\lambda_B > 0$ the tails are power laws:

$$\lim_{k\to\infty} k^{1+\lambda_A/\lambda_B}\,\mathbb{P}[B^* = k] = \frac{\theta}{\lambda_B}(1-q_B)^{1-\lambda_A/\lambda_B}\,\Gamma\Big(1 + \frac{\lambda_A}{\lambda_B}\Big).$$

**Proposition (clone statistics).** The number of clones with size in a set $I$ converges to a $\mathrm{Poisson}\big(\frac{\theta}{\lambda_A}\mathbb{P}[Y_i(\xi_i) \in I]\big)$ variable, and the largest clone $M^*$ satisfies $\mathbb{P}[M^* \le k] = \exp\!\big(-\frac{\theta}{\lambda_A}\mathbb{P}[Y_i(\xi_i) > k]\big)$.

**Site frequency spectrum.** In a neutral multi-site model with $S$ sites, cells divide at rate $a$ and die at rate $b_n = b(1 - \mu_n)$, with $\lambda = a - b > 0$, and at each division, for each site, with probability $\mu_n$ exactly one daughter receives a mutation at that site (a mutated site stays mutated); the mutant count at each site is then a two-type model with $\alpha_A + \nu_n = \alpha_B = a$, $\beta_A = \beta_B = b_n$ and $\nu_n = \mu_n a$. Let $\sigma'_n$ be the first time the population reaches $n$. If $n\mu_n a \to \theta$, then, conditioned on $\sigma'_n < \infty$, the expected number of sites carried by exactly $k$ cells at time $\sigma'_n$ converges to $S\,\mathbb{P}[B^* = k]$, where $B^*$ is the compound Poisson variable above with $\alpha_A = \alpha_B = a$ and $\beta_A = \beta_B = b$, so that $\lambda_A = \lambda_B = \lambda$. The source's Proposition 7.3 prints $\beta_A = \beta_B = a$; this is a misprint, since the limiting death rate is $\lim b_n = b$, and $\beta_A = a$ would give $\lambda_A = 0$, outside the supercritical setting $\lambda_A > 0$ of the limit theorems.

## Depends on

- [Growth-rate trichotomy for mutants in the two-type birth–death model](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md)

## Expansion

On survival, $A(\rho_n + t) \approx n e^{\lambda_A t}$, so the mutation intensity $\nu_n A(\rho_n + t)$ tends to $\theta e^{\lambda_A t}$ uniformly on half-lines with an integrable bound; dominated convergence yields the Poisson limit. A Poisson point with intensity $\theta e^{\lambda_A t}$ on $(-\infty, 0]$ has total mass $\theta/\lambda_A$ and ages distributed as $\mathrm{Exp}(\lambda_A)$, hence the compound Poisson form. Averaging the birth–death generating function over an exponential age and substituting $s = e^{-\lambda_B t}$ gives the hypergeometric $r(z)$, and its singularity at $z = 1$ produces the power-law exponent $1 + \lambda_A/\lambda_B$. Clone counts and the maximum follow from Poisson thinning.

## Sources

- David Cheek and Tibor Antal, "Mutation frequencies in a birth–death branching process", arXiv:1710.09783 (2017), Section 4 (Proposition 4.1, Theorem 4.2, Proposition 4.3, Remark 4.4, Propositions 4.5–4.6) and Section 7 (Proposition 7.3), <https://doi.org/10.48550/arXiv.1710.09783>. Published version: The Annals of Applied Probability 28 (2018) 3922–3947, <https://doi.org/10.1214/18-aap1413>.
