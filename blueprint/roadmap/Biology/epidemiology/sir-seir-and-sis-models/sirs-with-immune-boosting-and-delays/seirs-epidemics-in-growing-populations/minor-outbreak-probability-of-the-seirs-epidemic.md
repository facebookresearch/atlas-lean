# Minor-outbreak probability of the SEIRS epidemic

This page is about the probability that an SEIRS epidemic with disease deaths in a growing birth–death population dies out early, when it starts from one latent individual.

**Setting.** Without disease the population is a supercritical linear birth–death process: each individual gives birth at rate $\lambda$ and dies at rate $\mu$, with $\lambda>\mu$. A Markovian, uniformly mixing SEIRS disease spreads in it. A latent individual becomes infectious at rate $\nu$. An infective has infectious contacts at rate $\kappa$, recovers at rate $\delta$ and has an extra disease death rate $\sigma$. A recovered individual loses immunity at rate $\rho$. Let $L_\infty=E_\infty+I_\infty$ be the two-type branching process that approximates the early epidemic. In it, latent individuals become infectious at rate $\nu$ or die at rate $\mu$, and infectious individuals create latent ones at rate $\kappa$ and leave at rate $\mu+\delta+\sigma$. Its basic reproduction number is $R_0=\frac{\nu\kappa}{(\mu+\nu)(\delta+\mu+\sigma)}$. The probability of a minor outbreak $\pi$ is the probability that $L_\infty$, started from one latent individual, dies out: $\pi=P(\lim_t L_\infty(t)=0)$.

**Theorem.** The probability of a minor outbreak starting from one latent individual is $\pi=1$ if $R_0\le1$ and $\pi=\frac{\mu}{\mu+\nu}+\frac{\nu}{\mu+\nu}\,\frac{1}{R_0}$ if $R_0>1$.

## Expansion

An infective's offspring count is geometric with mean $R_0$, so the extinction probability of a line started by an infective is $1/R_0$. A latent individual either dies before becoming infectious, with probability $\mu/(\mu+\nu)$, or becomes an infective; this gives $\pi$.

## Sources

- Tom Britton, Désiré Ouédraogo, "SEIRS epidemics in growing populations", arXiv:1703.09581 (2017): Section 3.3, Theorem (probability of minor outbreak). <https://doi.org/10.48550/arXiv.1703.09581> Published version: Mathematical Biosciences (2018), as *SEIRS epidemics with disease fatalities in growing populations*, <https://doi.org/10.1016/j.mbs.2017.11.006>.
