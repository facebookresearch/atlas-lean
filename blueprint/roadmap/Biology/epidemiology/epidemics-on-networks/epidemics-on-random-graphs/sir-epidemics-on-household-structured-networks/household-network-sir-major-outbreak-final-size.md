# Household-network SIR major outbreak final size

This page is about an SIR epidemic in a large population that is partitioned into households and overlaid by a configuration-model network of global contacts. It asks what fraction of the population a major outbreak infects, through a branching process that approximates the susceptibility set of a random individual.

**Model.** A population of $m$ households, a fraction $\rho_n$ of which have size $n$ (mean size $\mu_H = \sum_n n\rho_n < \infty$), is overlaid by a configuration-model network of global contacts with degree law $D$, $P(D = k) = p_k$, mean $\mu_D$ and variance $\sigma_D^2$. The epidemic starts when one individual, chosen uniformly at random, becomes infected, and all other individuals are susceptible. Infectives have i.i.d. infectious periods $I$ with Laplace transform $\phi_I(\theta) = E[e^{-\theta I}]$; during $I$ an infective contacts each household member at rate $\lambda_L$ and each global neighbour at rate $\lambda_G$ (Poisson processes). Let $p_G = 1 - \phi_I(\lambda_G)$ be the probability of transmission to a given global neighbour, $\tilde\rho_n = n\rho_n/\mu_H$ the size-biased household-size law, $\tilde D$ the size-biased degree, $P(\tilde D = k) = kp_k/\mu_D$, and $\mu^{(n)}(\lambda_L)$ the mean number of other members infected in a single-household epidemic in a household of size $n$ started by one infective. For a non-negative integer-valued random variable $X$, $f_X(s) = E[s^X]$ is its probability generating function.

Early on, the infected households form a forward branching process, in which the offspring of a household are the households that members of its local epidemic contact globally. A major outbreak is one in which this process does not go extinct. The threshold parameter is
$$R_* = p_G\Big(\mu_{\tilde D - 1} + \mu_D \sum_{n \ge 1} \tilde\rho_n\, \mu^{(n)}(\lambda_L)\Big), \qquad \mu_{\tilde D - 1} = \mu_D + \frac{\sigma_D^2}{\mu_D} - 1 .$$

Each individual has a random list of the individuals it would contact if it were infected. In the directed graph with an arc from $i$ to $j$ whenever $j$ is on the list of $i$, the susceptibility set of $i$ is $i$ together with all individuals that have a chain of arcs to $i$. The local susceptibility set uses within-household contacts only. Let $M^{(n)}$ be the size, excluding the focal individual, of its local (within-household) susceptibility set, when it lives in a household of size $n$. The susceptibility set of a random individual is approximated by a branching process of households. $B$ is the number of individuals outside its household with an arc to a member of its local susceptibility set. $\tilde B$ is the offspring number of a typical later household, whose primary member has degree $\tilde D$ and one global neighbour already in the set. Their generating functions are
$$f_B(s) = \sum_n \tilde\rho_n f_D(1 - p_G + p_G s)\, f_{M^{(n)}}\big(f_D(1 - p_G + p_G s)\big), \quad f_{\tilde B}(s) = \sum_n \tilde\rho_n f_{\tilde D - 1}(1 - p_G + p_G s)\, f_{M^{(n)}}\big(f_D(1 - p_G + p_G s)\big).$$

**Theorem.** As $m \to \infty$, if $R_* > 1$ the fraction of the population infected by a major outbreak converges in probability to $z = 1 - f_B(\xi)$, with $\xi$ the smallest root of $f_{\tilde B}(s) = s$ in $[0,1]$.

## Expansion

The extinction probability of the backward process gives the probability that a given individual escapes a major outbreak, hence the final size.

## Sources

- F. Ball, D. Sirl, "Evaluation of vaccination strategies for SIR epidemics on random networks incorporating household structure", Journal of Mathematical Biology 76 (2018) 483–530, Sect. 2.2.2, paragraph after eqs. (2.5)–(2.7), <https://doi.org/10.1007/s00285-017-1139-0>, PMCID: PMC5754546.
