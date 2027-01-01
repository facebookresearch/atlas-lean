# Basic reproduction number of the SEIRS epidemic

This page is about the expected number of secondary cases caused by one case at the start of an SEIRS epidemic with disease deaths in a growing birth–death population.

**Setting.** Without disease the population is a supercritical linear birth–death process: each individual gives birth at rate $\lambda$ and dies at rate $\mu$, with $\lambda>\mu$. A Markovian, uniformly mixing SEIRS disease spreads in it. A latent individual becomes infectious at rate $\nu$. An infective has infectious contacts at rate $\kappa$, recovers at rate $\delta$ and has an extra disease death rate $\sigma$. A recovered individual loses immunity at rate $\rho$. The rates $\nu$ and $\delta$ are positive. Let $L_\infty=E_\infty+I_\infty$ be the [two-type branching process that approximates the early epidemic](branching-approximation-of-the-seirs-epidemic.md). In it, latent individuals become infectious at rate $\nu$ or die at rate $\mu$, and infectious individuals create latent ones at rate $\kappa$ and leave at rate $\mu+\delta+\sigma$. The [basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) $R_0$ is the expected number of secondary cases per primary case in a virgin population. That is the expected number of infectious contacts of one individual of $L_\infty$, counted from when it becomes latent.

**Theorem.** The basic reproduction number of $L_\infty$ is $R_0=\frac{\nu\kappa}{(\mu+\nu)(\delta+\mu+\sigma)}$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Branching approximation of the SEIRS epidemic](branching-approximation-of-the-seirs-epidemic.md)

## Proof depends on

- [Branching approximation of the SEIRS epidemic](branching-approximation-of-the-seirs-epidemic.md)

## Sources

- Tom Britton, Désiré Ouédraogo, "SEIRS epidemics in growing populations", arXiv:1703.09581 (2017): Section 2 (population and Markovian SEIRS model, event rates), Section 3.3, Theorem 3.4 (basic reproduction number). <https://doi.org/10.48550/arXiv.1703.09581> Published version: Mathematical Biosciences (2018), as *SEIRS epidemics with disease fatalities in growing populations*, <https://doi.org/10.1016/j.mbs.2017.11.006>.
