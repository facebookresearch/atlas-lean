# Malthusian parameter of the SEIRS epidemic

This page is about the exponential growth or decay rate of the branching process that describes the start of an SEIRS epidemic with disease deaths in a growing birth–death population.

**Setting.** Without disease the population is a supercritical linear birth–death process: each individual gives birth at rate $\lambda$ and dies at rate $\mu$, with $\lambda>\mu$. A Markovian, uniformly mixing SEIRS disease spreads in it. A latent individual becomes infectious at rate $\nu$. An infective has infectious contacts at rate $\kappa$, recovers at rate $\delta$ and has an extra disease death rate $\sigma$. A recovered individual loses immunity at rate $\rho$. The rates $\kappa$, $\nu$ and $\delta$ are positive. Let $L_\infty=E_\infty+I_\infty$ be the [two-type branching process that approximates the early epidemic](branching-approximation-of-the-seirs-epidemic.md). It starts from one latent individual. In it, latent individuals become infectious at rate $\nu$ or die at rate $\mu$, and infectious individuals create latent ones at rate $\kappa$ and leave at rate $\mu+\delta+\sigma$. The Malthusian parameter $\alpha$ of $L_\infty$ is its exponential growth or decay rate. It is the solution of $\int_0^\infty e^{-\alpha t}c(t)\,dt=1$, where $c(t)$ is the expected rate at which an individual has infectious contacts $t$ time units after it was infected.

**Theorem.** The Malthusian parameter of $L_\infty$ is $\alpha=-\Big(\mu+\frac{\nu+\delta+\sigma}{2}\Big)+\sqrt{\frac{(\nu-\delta-\sigma)^2}{4}+\kappa\nu}$.

## Depends on

- [Branching approximation of the SEIRS epidemic](branching-approximation-of-the-seirs-epidemic.md)

## Proof depends on

- [Branching approximation of the SEIRS epidemic](branching-approximation-of-the-seirs-epidemic.md)

## Proof sketch

The mean offspring matrix of the two-type process has generator $\begin{pmatrix}-(\mu+\nu)&\nu\\ \kappa&-(\mu+\delta+\sigma)\end{pmatrix}$, whose largest eigenvalue is $\alpha$.

## Sources

- Tom Britton, Désiré Ouédraogo, "SEIRS epidemics in growing populations", arXiv:1703.09581 (2017): Section 2 (population and Markovian SEIRS model, event rates), Section 3.3, Theorem 3.3 (Malthusian parameter). <https://doi.org/10.48550/arXiv.1703.09581> Published version: Mathematical Biosciences (2018), as *SEIRS epidemics with disease fatalities in growing populations*, <https://doi.org/10.1016/j.mbs.2017.11.006>.
