# CSS or zero-latency attractor when c2 exceeds b2

In a two-stage SIIRS epidemic where first-stage hosts can be superinfected, the pathogen evolves its first-stage latency. This page considers the case where first-stage progression decays faster with latency than transmission does. It asks where the evolution of latency can settle.

**Setting.** Fractions $S, I_1, I_2, R$ of a constant population (susceptible, first infection stage, second infection stage, recovered) follow the SIIRS model, with birth = death rate $\delta$, stage transmission rates $\alpha_i$, progression rates $\nu_i$, and loss of immunity $\mu$. The first-stage rates depend on a latency trait $\lambda \ge 0$:

$$\alpha_1[\lambda] = b_1 F[\lambda]^{-b_2} + \alpha_{1,\infty}, \qquad \nu_1[\lambda] = c_1 F[\lambda]^{-c_2} + \nu_{1,\infty},$$

with $F[0] = 1$, $F[\infty] = \infty$, $F' > 0$ and non-negative constants. Here $b_2$ is the transmission decay exponent and $c_2$ is the progression decay exponent. A mutant with latency $\lambda^*$ infects susceptibles and also superinfects resident first-stage hosts with relative propensity $\sigma > 0$, immediately replacing the resident strain. Mutant first-stage hosts are likewise superinfected by the resident. Second-stage and recovered hosts cannot be superinfected, and immunity is cross-protective.

**Fitness and attractors.** The fitness of a mutant $\lambda^*$ against a resident $\lambda$ is the invasion reproduction number $\mathcal{R}_0[\lambda,\lambda^*]$. This is the expected number of new mutant infections that one mutant first-stage infection produces in the resident population at its endemic equilibrium, and the mutant invades iff $\mathcal{R}_0[\lambda,\lambda^*] > 1$. A singular strategy is a latency $\lambda$ at which $\partial_{\lambda^*}\mathcal{R}_0[\lambda,\lambda^*]$ vanishes at $\lambda^* = \lambda$. It is interior if $0 < \lambda < \infty$. It is a fitness maximum if $\mathcal{R}_0[\lambda,\cdot]$ has a local maximum at $\lambda^* = \lambda$. An evolutionarily stable strategy (ESS) is a latency that no nearby mutant can invade. A latency is a local attractor (convergence stable) if, for residents with latency near it on either side, mutants with latency between the resident and it can invade, so that evolution by small mutations moves the resident towards it. A continuously stable strategy (CSS) is an interior singular strategy that is both an ESS and a local attractor. Zero latency is $\lambda = 0$.

**Theorem.** Assume $k = \alpha_2/(\nu_2+\delta) > 1$, the basic reproduction number of the second infection stage, and $c_2 > b_2$ ($\alpha_1$ concave as a function of $\nu_1$). Recall from [Fitness maxima when c2 exceeds b2](fitness-maxima-when-c2-exceeds-b2.md) that then every interior singular strategy is a fitness maximum (an ESS); there is an interior continuously stable strategy or a local attractor at zero latency.

## Depends on

- [Invasion reproduction number with superinfection](invasion-reproduction-number-with-superinfection.md)
- [Fitness maxima when c2 exceeds b2](fitness-maxima-when-c2-exceeds-b2.md)

## Proof depends on

- [Invasion reproduction number with superinfection](invasion-reproduction-number-with-superinfection.md)
- [Fitness maxima when c2 exceeds b2](fitness-maxima-when-c2-exceeds-b2.md)

## Sources

- C. M. Saad-Roy, B. T. Grenfell, S. A. Levin, L. Pellis, H. B. Stage, P. van den Driessche, N. S. Wingreen, "Superinfection and the evolution of an initial asymptomatic stage", Royal Society Open Science 8 (2021) 202212, Section 3.1 and electronic supplementary material, theorems 2, 4, <https://doi.org/10.1098/rsos.202212>, PMCID PMC7890506.
