# Latency outcomes under weak superinfection

In a two-stage SIIRS epidemic where first-stage hosts can be superinfected, the pathogen evolves its first-stage latency. This page considers the case where transmission decays faster than progression and superinfection is weak. It asks how the possible evolutionary outcomes compare with the model without superinfection.

**Setting.** Fractions $S, I_1, I_2, R$ of a constant population (susceptible, first infection stage, second infection stage, recovered) follow the SIIRS model, with birth = death rate $\delta$, stage transmission rates $\alpha_i$, progression rates $\nu_i$, and loss of immunity $\mu$. The first-stage rates depend on a latency trait $\lambda \ge 0$:

$$\alpha_1[\lambda] = b_1 F[\lambda]^{-b_2} + \alpha_{1,\infty}, \qquad \nu_1[\lambda] = c_1 F[\lambda]^{-c_2} + \nu_{1,\infty},$$

with $F[0] = 1$, $F[\infty] = \infty$, $F' > 0$ and non-negative constants. Here $b_2$ is the transmission decay exponent and $c_2$ is the progression decay exponent. A mutant with latency $\lambda^*$ infects susceptibles and also superinfects resident first-stage hosts with relative propensity $\sigma > 0$, immediately replacing the resident strain. Mutant first-stage hosts are likewise superinfected by the resident. Second-stage and recovered hosts cannot be superinfected, and immunity is cross-protective. The model without superinfection is the case $\sigma = 0$.

**Fitness and outcomes.** The fitness of a mutant $\lambda^*$ against a resident $\lambda$ is the invasion reproduction number $\mathcal{R}_0[\lambda,\lambda^*]$, the expected number of new mutant infections that one mutant first-stage infection produces in the resident population at its endemic equilibrium. The mutant invades iff $\mathcal{R}_0[\lambda,\lambda^*] > 1$. An ESS (evolutionarily stable strategy) is a latency that no nearby mutant can invade. Zero latency is $\lambda = 0$, maximal latency is $\lambda = \infty$, and bistability means locally stable ESSs at both zero and maximal latency. Let $k = \alpha_2/(\nu_2+\delta)$, the basic reproduction number of the second infection stage, and let $\tau = \frac{1}{\nu_2+\delta} + \frac{\nu_2}{\nu_2+\delta}\cdot\frac{1}{\mu+\delta}$ be the mean time a host spends immune to superinfection after leaving the first stage.

**Theorem.** Assume $k > 1$ and $b_2 > c_2$ ($\alpha_1$ convex in $\nu_1$). For $\sigma < (1 - \tau\delta)/k$ the outcomes match the model without superinfection (ESS at zero latency, at maximal latency, or bistability).

## Expansion

The thresholds on $\sigma$ compare the superinfection opportunity in the first stage with $k$ and with the fraction $\tau\delta$ of hosts dying while protected.

## Depends on

- [Invasion reproduction number with superinfection](invasion-reproduction-number-with-superinfection.md)

## Proof depends on

- [Invasion reproduction number with superinfection](invasion-reproduction-number-with-superinfection.md)

## Sources

- C. M. Saad-Roy, B. T. Grenfell, S. A. Levin, L. Pellis, H. B. Stage, P. van den Driessche, N. S. Wingreen, "Superinfection and the evolution of an initial asymptomatic stage", Royal Society Open Science 8 (2021) 202212, Section 3.1 and figure 2a, <https://doi.org/10.1098/rsos.202212>, PMCID PMC7890506.
