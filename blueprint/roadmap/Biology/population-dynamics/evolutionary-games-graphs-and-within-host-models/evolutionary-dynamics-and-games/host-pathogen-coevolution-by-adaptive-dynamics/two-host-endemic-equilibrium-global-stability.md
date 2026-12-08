# Two-host endemic equilibrium global stability

After host resistance branches, two host strains share one pathogen. This page concerns the long-term ecological behaviour of the resulting two-host, one-pathogen susceptible-infected model with density-dependent mortality.

**Two-host model.** Two susceptible host strains with densities $S_1, S_2$ and resistance traits $x_{11}, x_{12}$, and infected hosts $I$ (which neither reproduce nor recover) carrying a pathogen of virulence $x_2$, with total density $N = S_1 + S_2 + I$ and density-dependent mortality $m(N) = m_0 + m_1 N$, obey

$$\dot S_j = b(x_{1j})S_j - \beta(x_{1j} - x_2)S_jI - m(N)S_j \quad (j = 1, 2), \qquad \dot I = \sum_{j=1}^{2}\beta(x_{1j} - x_2)S_jI - \alpha(x_2)I - m(N)I.$$

Here $b$ is the birth rate of susceptible hosts, $\beta$ the transmission rate, $\alpha$ the disease-related death rate, $m_0$ the natural death rate and $m_1 > 0$ the strength of density dependence. $b' < 0$ (resistance is costly), $\alpha' > 0$ (virulence kills the host) and $\beta$ is decreasing in its argument (an asymmetric interaction). The endemic equilibrium is the equilibrium $(S_1^*, S_2^*, I^*)$ of this model with all components positive.

**Proposition.** For two host strains and one pathogen, the endemic equilibrium is again globally stable: when $(S_1^*, S_2^*, I^*)$ exists with all components positive, it is globally asymptotically stable in the open positive orthant.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

After host branching, two host strains coexist with one pathogen.

## Sources

- Y. Yang, C. Ma, J. Zu, "Coevolutionary dynamics of host-pathogen interaction with density-dependent mortality", Journal of Mathematical Biology 85 (2022) 15, Proposition 3, <https://doi.org/10.1007/s00285-022-01782-8>, PMCID PMC9309463.
