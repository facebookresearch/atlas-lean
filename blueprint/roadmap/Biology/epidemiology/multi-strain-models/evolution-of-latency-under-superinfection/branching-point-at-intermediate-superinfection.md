# Branching point at intermediate superinfection

In a two-stage SIIRS epidemic where first-stage hosts can be superinfected, the pathogen evolves its first-stage latency. This page considers the case where transmission decays faster than progression and superinfection has an intermediate strength. It asks whether evolution can reach a branching point.

**Setting.** Fractions $S, I_1, I_2, R$ of a constant population (susceptible, first infection stage, second infection stage, recovered) follow the SIIRS model, with birth = death rate $\delta$, stage transmission rates $\alpha_i$, progression rates $\nu_i$, and loss of immunity $\mu$. The first-stage rates depend on a latency trait $\lambda \ge 0$:

$$\alpha_1[\lambda] = b_1 F[\lambda]^{-b_2} + \alpha_{1,\infty}, \qquad \nu_1[\lambda] = c_1 F[\lambda]^{-c_2} + \nu_{1,\infty},$$

with $F[0] = 1$, $F[\infty] = \infty$, $F' > 0$ and non-negative constants. Here $b_1$ and $c_1$ are the amplitudes of the latency-dependent parts of transmission and progression, $b_2$ is the transmission decay exponent, $c_2$ is the progression decay exponent, and $\alpha_{1,\infty}$, $\nu_{1,\infty}$ are the first-stage transmission and progression rates at maximal latency. A mutant with latency $\lambda^*$ infects susceptibles and also superinfects resident first-stage hosts with relative propensity $\sigma > 0$, immediately replacing the resident strain. Mutant first-stage hosts are likewise superinfected by the resident. Second-stage and recovered hosts cannot be superinfected, and immunity is cross-protective.

**Fitness and branching.** The fitness of a mutant $\lambda^*$ against a resident $\lambda$ is the invasion reproduction number $\mathcal{R}_0[\lambda,\lambda^*]$, the expected number of new mutant infections that one mutant first-stage infection produces in the resident population at its endemic equilibrium. The mutant invades iff $\mathcal{R}_0[\lambda,\lambda^*] > 1$. A singular strategy is a latency at which $\partial_{\lambda^*}\mathcal{R}_0[\lambda,\lambda^*]$ vanishes at $\lambda^* = \lambda$. It is convergence stable if, for residents with latency on either side of it, mutants with latency between the resident and the singular strategy can invade. An evolutionary branching point is a convergence-stable singular strategy that nearby mutants can invade. Two strains are mutually invasible if each can invade the other when it is resident. Let $k = \alpha_2/(\nu_2+\delta)$, the basic reproduction number of the second infection stage, and let $\tau = \frac{1}{\nu_2+\delta} + \frac{\nu_2}{\nu_2+\delta}\cdot\frac{1}{\mu+\delta}$ be the mean time a host spends immune to superinfection after leaving the first stage.

**Theorem.** Assume $k > 1$, and let $(1-\tau\delta)/k < \sigma < (1 + \nu_{1,\infty}\tau)/k$. Then a unique branching point can exist: there are trade-off constants $b_1, c_1 > 0$ and $b_2 > c_2$ ($\alpha_1$ convex in $\nu_1$) for which an intermediate range of $\alpha_{1,\infty}/\delta$ yields a unique evolutionary branching point: convergence stable but invadable, after which strains of different latency are mutually invasible.

## Expansion

Without superinfection the mutant's fitness is its basic reproduction number times $\hat S$, the susceptible fraction at the resident equilibrium, so evolution minimizes the susceptible "resource" and branching is impossible. The thresholds on $\sigma$ compare the superinfection opportunity in the first stage with $k$ and with the fraction $\tau\delta$ of hosts dying while protected. A convergence-stable fitness minimum is an evolutionary branching point. Numerically, coexisting coalitions at zero and infinite latency can then be evolutionarily stable.

## Depends on

- [Invasion reproduction number with superinfection](invasion-reproduction-number-with-superinfection.md)
- [Evolutionary branching point](../../../population-dynamics/classification-of-adaptive-dynamics-singular-str/branching-point.md)

## Proof depends on

- [Invasion reproduction number with superinfection](invasion-reproduction-number-with-superinfection.md)

## Sources

- C. M. Saad-Roy, B. T. Grenfell, S. A. Levin, L. Pellis, H. B. Stage, P. van den Driessche, N. S. Wingreen, "Superinfection and the evolution of an initial asymptomatic stage", Royal Society Open Science 8 (2021) 202212, Section 3.1, figure 2b and electronic supplementary material, Expanded Results, <https://doi.org/10.1098/rsos.202212>, PMCID PMC7890506.
