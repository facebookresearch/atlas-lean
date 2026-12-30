# Branching approximation of the SEIRS epidemic

This page is about the start of an SEIRS epidemic with disease deaths in a growing birth–death population. It asks how the number of infected individuals behaves while it is still small, compared with a branching process, as the initial population size grows.

**Setting.** Without disease the population is a supercritical linear birth–death process: each individual gives birth at rate $\lambda$ and dies at rate $\mu$, with $\lambda>\mu$. A Markovian, uniformly mixing SEIRS disease spreads in it with states $(S,E,I,R)$ and $N=S+E+I+R$: infection at rate $\kappa SI/N$, end of latency at rate $\nu$ per latent individual, recovery at rate $\delta$, extra disease death at rate $\sigma$ (infectives die at rate $\mu+\sigma$), and loss of immunity at rate $\rho$. The rates $\nu$ and $\delta$ are positive. Newborns are susceptible. Start with $n$ susceptibles and one latent individual. Let $E_n$ and $I_n$ be the numbers of latent and infectious individuals at time $t$, and let $L_n=E_n+I_n$. The branching process $L_\infty=E_\infty+I_\infty$ counts latent ($E_\infty$) and infectious ($I_\infty$) individuals and starts from one latent individual.

**Theorem.** As $n\to\infty$, $L_n$ converges weakly on finite time intervals to a two-type branching process $L_\infty$ in which latent individuals become infectious at rate $\nu$ or die at rate $\mu$, and infectious individuals create latent ones at rate $\kappa$ and leave at rate $\mu+\delta+\sigma$.

## Depends on

- The population is a linear birth–death process with birth rate $\lambda$ and death rate $\mu$, as described in the setting; it has no definition page yet.

## Proof depends on

- Also uses the branching-process approximation of the initial phase of an epidemic (Diekmann, Heesterbeek and Britton, 2013), which has no page yet.

## Proof sketch

While infected individuals are few, almost every contact is with a susceptible, so infections form a branching process; the coupling with $L_\infty$ holds on finite intervals as $n\to\infty$.

## Sources

- Tom Britton, Désiré Ouédraogo, "SEIRS epidemics in growing populations", arXiv:1703.09581 (2017): Section 2 (population and Markovian SEIRS model, event rates), Section 3.2, Theorem 3.2 (approximation of the initial phase). <https://doi.org/10.48550/arXiv.1703.09581> Published version: Mathematical Biosciences (2018), as *SEIRS epidemics with disease fatalities in growing populations*, <https://doi.org/10.1016/j.mbs.2017.11.006>.
