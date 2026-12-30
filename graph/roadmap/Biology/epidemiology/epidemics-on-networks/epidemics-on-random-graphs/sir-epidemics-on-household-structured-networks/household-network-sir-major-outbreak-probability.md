# Household-network SIR major outbreak probability

This page is about an SIR epidemic in a large population that is partitioned into households and overlaid by a configuration-model network of global contacts. It asks for the probability that an epidemic started by one randomly chosen infective becomes a major outbreak.

**Model.** A population of $m$ households, a fraction $\rho_n$ of which have size $n$ (mean size $\mu_H = \sum_n n\rho_n < \infty$), is overlaid by a configuration-model network of global contacts with degree law $D$, $P(D = k) = p_k$, mean $\mu_D$. The epidemic starts when one individual, chosen uniformly at random, becomes infected, and all other individuals are susceptible. Infectives have i.i.d. infectious periods $I$; during $I$ an infective contacts each household member at rate $\lambda_L$ and each global neighbour at rate $\lambda_G$ (Poisson processes). Let $\tilde D$ be the size-biased degree, $P(\tilde D = k) = kp_k/\mu_D$.

Early on, the infected households form a branching process. The offspring of a household are the households that members of the local (within-household) epidemic in it contact globally. The primary case of the initial household is the initial infective, with $D$ global neighbours. The primary case of a later household was infected through a global edge, so it has $\tilde D - 1$ further global neighbours. $p_{\mathrm{maj}}$ is the probability that a major outbreak occurs, that is, that this branching process does not go extinct. For a non-negative integer-valued random variable $X$, $f_X(s) = E[s^X]$.

**Theorem.** With $C$, $\tilde C$ the offspring numbers of the initial and of a typical later household, $p_{\mathrm{maj}} = 1 - f_C(\sigma)$, where $\sigma$ is the smallest root in $[0,1]$ of $f_{\tilde C}(s) = s$ ($f_X$ denotes a probability generating function).

## Sources

- F. Ball, D. Sirl, "Evaluation of vaccination strategies for SIR epidemics on random networks incorporating household structure", Journal of Mathematical Biology 76 (2018) 483–530, Sect. 2.1 (model), Sect. 2.2.1, paragraph after eq. (2.4), <https://doi.org/10.1007/s00285-017-1139-0>, PMCID: PMC5754546.
