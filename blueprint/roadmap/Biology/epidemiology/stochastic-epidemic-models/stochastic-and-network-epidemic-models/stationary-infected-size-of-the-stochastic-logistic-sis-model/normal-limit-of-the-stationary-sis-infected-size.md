# Normal limit of the stationary SIS infected size

This page is about the long-run number of infected individuals in the stochastic logistic SIS birth-death chain with an external infection source at state $0$. It asks which limit law describes this number as the population size $M$ grows, when the reproduction number is greater than one.

**Model.** In a population of constant size $M$, the number of infected individuals $I$ is a birth-death chain on $\{0,\dots,M\}$. Lifetimes are exponential with rate $\alpha$ and each death is replaced by a susceptible newborn, so $I \to I-1$ at rate $\mu_i = \alpha i$ for $1 \le i \le M$. Infection occurs at the logistic rate $\beta i(M-i)/M$, which vanishes at $i = 0$, so $0$ would be absorbing. An external infection rate $\epsilon > 0$ is added at state $0$ only: the upward rates are $\lambda_0 = \epsilon$, $\lambda_i = \beta i(M-i)/M$ for $1 \le i \le M-1$, and there is no upward transition from $M$. The chain is then irreducible with stationary distribution $\pi^{[\epsilon]}_M(i) = \theta_i/\sum_{j=0}^{M}\theta_j$, where $\theta_0 = 1$ and $\theta_i = \frac{\lambda_0\lambda_1\cdots\lambda_{i-1}}{\mu_1\cdots\mu_i}$ for $1 \le i \le M$. Let $R = \beta/\alpha$ be the reproduction number. Adding $\epsilon$ to the infection rate at every state would give a different chain with different stationary weights. The theorem below is about the chain just defined.

The stationary infected size is a random number of infected individuals whose law is $\pi^{[\epsilon]}_M$. The limit below is taken as $M \to \infty$ with $\alpha$, $\beta$ and $\epsilon$ fixed.

**Theorem.** Assume $R > 1$ and $\epsilon > 0$ fixed. The stationary infected size is asymptotically normal with mean $(1 - \tfrac{1}{R})M$ and variance $\tfrac{M}{R}$.

## Expansion

Written in terms of the number of susceptibles $M - k$, the stationary weights form a Poisson$(M/R)$ law tilted by the slowly varying factor $M/k$, which near the bulk is essentially the constant $R/(R-1)$. The Poisson law with mean $M/R$ is asymptotically normal with variance $M/R$, giving the stated limit for $k = M - X$, where $X$ is the Poisson$(M/R)$ number of susceptibles. This matches the deterministic endemic level $I^* = (1-1/R)M$ of the logistic SIS equation $\dot I = \beta I(1 - I/M) - \alpha I$.

## Sources

- A. H. Nzokem, "SIS Epidemic Model: Birth-and-Death Markov Chain Approach", arXiv:2102.08992 (2021), Theorem 3.10, <https://doi.org/10.48550/arXiv.2102.08992>.
