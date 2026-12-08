# Basic reproduction number of the SEIRS epidemic

This page is about the expected number of secondary cases caused by one case at the start of an SEIRS epidemic with disease deaths in a growing birth–death population.

**Setting.** Without disease the population is a supercritical linear birth–death process: each individual gives birth at rate $\lambda$ and dies at rate $\mu$, with $\lambda>\mu$. A Markovian, uniformly mixing SEIRS disease spreads in it. A latent individual becomes infectious at rate $\nu$. An infective has infectious contacts at rate $\kappa$, recovers at rate $\delta$ and has an extra disease death rate $\sigma$. A recovered individual loses immunity at rate $\rho$. Let $L_\infty=E_\infty+I_\infty$ be the two-type branching process that approximates the early epidemic. In it, latent individuals become infectious at rate $\nu$ or die at rate $\mu$, and infectious individuals create latent ones at rate $\kappa$ and leave at rate $\mu+\delta+\sigma$. The basic reproduction number $R_0$ is the expected number of secondary cases per primary case in a virgin population. That is the expected number of infectious contacts of one individual of $L_\infty$, counted from when it becomes latent.

**Theorem.** The basic reproduction number of $L_\infty$ is $R_0=\frac{\nu\kappa}{(\mu+\nu)(\delta+\mu+\sigma)}$. It does not depend on $\rho$, so it is the same for the SEIR, SEIS and SEIRS models.

Here $\nu/(\mu+\nu)$ is the probability of surviving the latent period and $\kappa/(\mu+\delta+\sigma)$ the mean number of infectious contacts, so $R_0$ grows with $\kappa,\nu$ and falls with $\mu,\delta,\sigma$.

## Sources

- Tom Britton, Désiré Ouédraogo, "SEIRS epidemics in growing populations", arXiv:1703.09581 (2017): Section 3.3, Theorem (basic reproduction number) and the remarks after it. <https://doi.org/10.48550/arXiv.1703.09581> Published version: Mathematical Biosciences (2018), as *SEIRS epidemics with disease fatalities in growing populations*, <https://doi.org/10.1016/j.mbs.2017.11.006>.
