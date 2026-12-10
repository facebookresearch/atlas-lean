# SEIRS minor outbreak from m latent, k infectious

This page is about the probability that an SEIRS epidemic with disease deaths in a growing birth–death population dies out early, when it starts from several latent and infectious individuals instead of one.

**Setting.** Without disease the population is a supercritical linear birth–death process: each individual gives birth at rate $\lambda$ and dies at rate $\mu$, with $\lambda>\mu$. A Markovian, uniformly mixing SEIRS disease spreads in it. A latent individual becomes infectious at rate $\nu$. An infective has infectious contacts at rate $\kappa$, recovers at rate $\delta$ and has an extra disease death rate $\sigma$. A recovered individual loses immunity at rate $\rho$. Let $L_\infty=E_\infty+I_\infty$ be the two-type branching process that approximates the early epidemic. In it, latent individuals become infectious at rate $\nu$ or die at rate $\mu$, and infectious individuals create latent ones at rate $\kappa$ and leave at rate $\mu+\delta+\sigma$. Its basic reproduction number is $R_0=\frac{\nu\kappa}{(\mu+\nu)(\delta+\mu+\sigma)}$. Let $\pi$ be the probability that $L_\infty$ dies out (a minor outbreak) when it starts from one latent individual. Its value is on [Minor-outbreak probability of the SEIRS epidemic](minor-outbreak-probability-of-the-seirs-epidemic.md). Let $\pi_{(m,k)}$ be the same probability when $L_\infty$ starts from $m$ latent and $k$ infectious individuals.

**Theorem.** For the probability of a minor outbreak, starting from $m$ latent and $k$ infectious individuals it is $\pi_{(m,k)}=\pi^m R_0^{-k}$ when $R_0>1$.

## Expansion

The extinction probability of a line started by an infective is $1/R_0$. Independence of lines gives $\pi_{(m,k)}$, which agrees with Allen and Lahodny's SEIR result.

## Sources

- Tom Britton, Désiré Ouédraogo, "SEIRS epidemics in growing populations", arXiv:1703.09581 (2017): Section 3.3, Corollary to the theorem on the probability of minor outbreak. <https://doi.org/10.48550/arXiv.1703.09581> Published version: Mathematical Biosciences (2018), as *SEIRS epidemics with disease fatalities in growing populations*, <https://doi.org/10.1016/j.mbs.2017.11.006>.
