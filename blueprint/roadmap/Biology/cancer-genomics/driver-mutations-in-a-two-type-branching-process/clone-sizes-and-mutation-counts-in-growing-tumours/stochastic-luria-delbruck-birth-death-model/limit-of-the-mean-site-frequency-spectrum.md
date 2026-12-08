# Limit of the mean site frequency spectrum

This page looks at a neutral model of a growing tumour that tracks mutations at many sites of the genome. It asks how many sites, on average, are mutated in exactly $k$ cells at the first time the population reaches size $n$, when the population is large and the mutation probability is small.

**Setting.** In a neutral multi-site model with $S$ sites, cells divide at rate $a$ and die at rate $b_n = b(1 - \mu_n)$, with $\lambda = a - b > 0$, and at each division, for each site, with probability $\mu_n$ exactly one daughter receives a mutation at that site (a mutated site stays mutated). The mutant count at each site is then a two-type model with $\alpha_A + \nu_n = \alpha_B = a$, $\beta_A = \beta_B = b_n$ and $\nu_n = \mu_n a$. Here $\alpha_A, \beta_A$ are the wildtype birth and death rates, $\alpha_B, \beta_B$ the mutant birth and death rates and $\nu_n$ the mutation rate of the two-type model of [the growth-rate trichotomy](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md), with $\lambda_A = \alpha_A - \beta_A$ and $\lambda_B = \alpha_B - \beta_B$. A site is carried by a cell when that cell is mutated at the site. Let $\sigma'_n$ be the first time the population reaches $n$.

**The compound Poisson variable.** As in [Compound Poisson limit of the number of mutants](compound-poisson-limit-of-the-number-of-mutants.md), $B^* = \sum_{i=1}^{K^*} Y_i(\xi_i)$. Here $K^* \sim \mathrm{Poisson}(\theta/\lambda_A)$, the clone ages $\xi_i$ are i.i.d. exponential random variables with rate $\lambda_A$, and the $Y_i$ are birth–death processes with birth rate $\alpha_B$, death rate $\beta_B$ and $Y_i(0) = 1$, all mutually independent. $\mathbb{P}[B^* = k]$ is the probability that $B^*$ equals the non-negative integer $k$.

**Proposition.** If $n\mu_n a \to \theta$, then, conditioned on $\sigma'_n < \infty$, the expected number of sites carried by exactly $k$ cells at time $\sigma'_n$ converges to $S\,\mathbb{P}[B^* = k]$, where $B^*$ is the compound Poisson variable above with $\alpha_A = \alpha_B = a$ and $\beta_A = \beta_B = b$, so that $\lambda_A = \lambda_B = \lambda$.

The death rates of $B^*$ are $\beta_A = \beta_B = b$, the limit of $b_n$, and not $a$: $\beta_A = a$ would give $\lambda_A = 0$, outside the supercritical setting $\lambda_A > 0$ of the limit theorems.

## Depends on

- [Growth-rate trichotomy for mutants in the two-type birth–death model](growth-rate-trichotomy-for-mutants-in-the-two-type-birth-death-model.md)
- [Compound Poisson limit of the number of mutants](compound-poisson-limit-of-the-number-of-mutants.md)

## Proof depends on

- [Compound Poisson limit of the number of mutants](compound-poisson-limit-of-the-number-of-mutants.md)

## Sources

- David Cheek and Tibor Antal, "Mutation frequencies in a birth–death branching process", arXiv:1710.09783 (2017), Section 7, Proposition 7.3 (Large population small mutation limit), <https://doi.org/10.48550/arXiv.1710.09783>. Published version: The Annals of Applied Probability 28 (2018) 3922–3947, <https://doi.org/10.1214/18-aap1413>.
