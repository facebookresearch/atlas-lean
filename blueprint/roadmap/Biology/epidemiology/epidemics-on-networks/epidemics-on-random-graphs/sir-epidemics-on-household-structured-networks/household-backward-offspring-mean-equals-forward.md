# Household backward offspring mean equals forward

This page is about an SIR epidemic in a population partitioned into households and overlaid by a configuration-model network of global contacts. It compares the mean offspring number of a typical later household in the forward process of infected households with that in the backward process that approximates a susceptibility set.

**Model.** A population of $m$ households, a fraction $\rho_n$ of which have size $n$ (mean size $\mu_H = \sum_n n\rho_n < \infty$), is overlaid by a configuration-model network of global contacts with degree law $D$, $P(D = k) = p_k$, mean $\mu_D$. Infectives have i.i.d. infectious periods $I$ with Laplace transform $\phi_I(\theta) = E[e^{-\theta I}]$; during $I$ an infective contacts each household member at rate $\lambda_L$ and each global neighbour at rate $\lambda_G$ (Poisson processes). Let $p_G = 1 - \phi_I(\lambda_G)$ be the probability of transmission to a given global neighbour, $\tilde\rho_n = n\rho_n/\mu_H$ the size-biased household-size law, and $\tilde D$ the size-biased degree, $P(\tilde D = k) = kp_k/\mu_D$. For a non-negative integer-valued random variable $X$, $f_X(s) = E[s^X]$ is its probability generating function.

**Forward process.** Early on, the infected households form a branching process, in which the offspring of a household are the households that members of its local (within-household) epidemic contact globally. $\tilde C$ is the offspring number of a typical later (non-initial) household, whose primary case was infected through a global edge.

**Backward process.** Each individual has a random list of the individuals it would contact if it were infected. In the directed graph with an arc from $i$ to $j$ whenever $j$ is on the list of $i$, the susceptibility set of $i$ is $i$ together with all individuals that have a chain of arcs to $i$. The local susceptibility set uses within-household contacts only. Let $M^{(n)}$ be the size, excluding the focal individual, of its local (within-household) susceptibility set, when it lives in a household of size $n$. The susceptibility set of a random individual is approximated by a branching process of households. $\tilde B$ is the offspring number of a typical later household in this process: the number of individuals outside that household with an arc to a member of the local susceptibility set of its primary member, who has degree $\tilde D$ and one global neighbour already in the set. Its generating function is
$$f_{\tilde B}(s) = \sum_n \tilde\rho_n f_{\tilde D - 1}(1 - p_G + p_G s)\, f_{M^{(n)}}\big(f_D(1 - p_G + p_G s)\big).$$

**Lemma.** For these processes, $E[\tilde B] = E[\tilde C]$.

## Expansion

The forward process (who can I infect) and the backward process (who could infect me) have different offspring laws but the same mean, so they share the threshold.

## Sources

- F. Ball, D. Sirl, "Evaluation of vaccination strategies for SIR epidemics on random networks incorporating household structure", Journal of Mathematical Biology 76 (2018) 483–530, Sect. 2.2.2, paragraph after eqs. (2.5)–(2.7), <https://doi.org/10.1007/s00285-017-1139-0>, PMCID: PMC5754546.
