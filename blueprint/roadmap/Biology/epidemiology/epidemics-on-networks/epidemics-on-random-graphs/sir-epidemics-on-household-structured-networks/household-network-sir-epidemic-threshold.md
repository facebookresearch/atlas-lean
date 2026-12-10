# Household-network SIR epidemic threshold

This page is about an SIR epidemic in a large population that is partitioned into households and overlaid by a configuration-model network of global contacts. It asks when an epidemic started by one infective can take off, in terms of a household-level threshold parameter.

**Model.** A population of $m$ households, a fraction $\rho_n$ of which have size $n$ (mean size $\mu_H = \sum_n n\rho_n < \infty$), is overlaid by a configuration-model network of global contacts with degree law $D$, $P(D = k) = p_k$, mean $\mu_D$ and variance $\sigma_D^2$. The epidemic starts when one individual, chosen uniformly at random, becomes infected, and all other individuals are susceptible. Infectives have i.i.d. infectious periods $I$ with Laplace transform $\phi_I(\theta) = E[e^{-\theta I}]$; during $I$ an infective contacts each household member at rate $\lambda_L$ and each global neighbour at rate $\lambda_G$ (Poisson processes). Let $p_G = 1 - \phi_I(\lambda_G)$ be the probability of transmission to a given global neighbour, $\tilde\rho_n = n\rho_n/\mu_H$ the size-biased household-size law, $\tilde D$ the size-biased degree, $P(\tilde D = k) = kp_k/\mu_D$, $\mu_{\tilde D - 1}$ the mean of $\tilde D - 1$, and $\mu^{(n)}(\lambda_L)$ the mean number of other members infected in a single-household epidemic in a household of size $n$ started by one infective.

In the branching process of infected households, the offspring of a household are the households that members of the local (within-household) epidemic in it contact globally. The process is supercritical when its extinction probability is strictly less than one.

**Theorem.** As $m \to \infty$ the infected households form, early on, a branching process; it is supercritical iff $R_* > 1$, where
$$R_* = p_G\Big(\mu_{\tilde D - 1} + \mu_D \sum_{n \ge 1} \tilde\rho_n\, \mu^{(n)}(\lambda_L)\Big), \qquad \mu_{\tilde D - 1} = \mu_D + \frac{\sigma_D^2}{\mu_D} - 1 .$$

## Expansion

A household reached through a global edge has a primary case with $\tilde D - 1$ free global edges, each transmitting with probability $p_G$; the $\mu^{(n)}$ secondary cases it generates locally each carry a fresh degree $D$. Size-biasing by $n$ appears because a globally contacted individual lands in a household of size $n$ with probability $\tilde\rho_n$. Reducing to $\mu^{(n)} \equiv 0$ (for example, all households of size $1$) recovers the configuration-model threshold $p_G\,\mu_{\tilde D - 1}$. The standard households model, with homogeneously mixing global contacts, is not a special case: $D \equiv 0$ removes all global contacts, makes $\mu_D = 0$ and leaves $\mu_{\tilde D - 1}$ undefined.

## Sources

- F. Ball, D. Sirl, "Evaluation of vaccination strategies for SIR epidemics on random networks incorporating household structure", Journal of Mathematical Biology 76 (2018) 483–530, Sect. 2.2.1, eq. (2.4), <https://doi.org/10.1007/s00285-017-1139-0>, PMCID: PMC5754546.
