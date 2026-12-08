# Continuous stability after host branching

After host resistance branches, two host strains and one pathogen keep coevolving. This page asks when their joint singular strategy is a final outcome of that coevolution, one that attracts it and that no nearby mutant can invade.

**Two-host model.** Two susceptible host strains with densities $S_1, S_2$ and resistance traits $x_{11}, x_{12}$, and infected hosts $I$ (which neither reproduce nor recover) carrying a pathogen of virulence $x_2$, with total density $N = S_1 + S_2 + I$ and density-dependent mortality $m(N) = m_0 + m_1 N$, obey

$$\dot S_j = b(x_{1j})S_j - \beta(x_{1j} - x_2)S_jI - m(N)S_j \quad (j = 1, 2), \qquad \dot I = \sum_{j=1}^{2}\beta(x_{1j} - x_2)S_jI - \alpha(x_2)I - m(N)I.$$

Here $b$ is the birth rate of susceptible hosts, $\beta$ the transmission rate, $\alpha$ the disease-related death rate, $m_0$ the natural death rate and $m_1 > 0$ the strength of density dependence. $b' < 0$, $\alpha' > 0$ and $\beta$ is decreasing in its argument. Assume the endemic equilibrium $(S_1^*, S_2^*, I^*)$ has all components positive, and write $N^* = S_1^* + S_2^* + I^*$.

**Invasion fitness and canonical equation.** A rare mutant host $y_1$ or pathogen $y_2$ in this resident community has invasion fitness

$$f_1(y_1; x_{11}, x_{12}, x_2) = b(y_1) - \beta(y_1 - x_2)I^* - m(N^*), \qquad f_2(y_2; x_{11}, x_{12}, x_2) = \sum_{j=1}^{2}\beta(x_{1j} - y_2)S_j^* - \alpha(y_2) - m(N^*).$$

With small rare mutations, arising in one strain at a time,

$$\frac{dx_{1j}}{d\tau} = \tfrac12\mu_1\sigma_1^2 S_j^*\,g_{1j} \quad (j = 1, 2), \qquad \frac{dx_2}{d\tau} = \tfrac12\mu_2\sigma_2^2 I^*\,g_2,$$

where $g_{1j} = \partial f_1/\partial y_1$ at $y_1 = x_{1j}$ and $g_2 = \partial f_2/\partial y_2$ at $y_2 = x_2$ are the selection gradients. $\tau$ is evolutionary time. $\mu_1$ (resp. $\mu_2$) is the probability that a birth event in the host (resp. pathogen) is a mutant, and $\sigma_1^2$ (resp. $\sigma_2^2$) is the variance of the phenotypic effect of a host (resp. pathogen) mutation.

**Singular strategies.** A singular strategy is a triple $(x_{11}^*, x_{12}^*, x_2^*)$ at which $g_{11} = g_{12} = g_2 = 0$. It is convergence stable when it is a locally asymptotically stable equilibrium of this canonical equation. The corresponding second-derivative conditions say that each fitness has a local maximum at its own resident traits: $b''(x_{1j}^*) - \beta''(x_{1j}^* - x_2^*)I^* < 0$ for $j = 1, 2$, and $\sum_{j=1}^{2}\beta''(x_{1j}^* - x_2^*)S_j^* - \alpha''(x_2^*) < 0$. A singular strategy is continuously stable when it is convergence stable and evolutionarily stable.

**Theorem.** For two host strains and one pathogen, with the endemic equilibrium positive, a convergence-stable singular strategy satisfying the corresponding second-derivative conditions is continuously stable.

## Depends on

- [Convergence stability](../../../classification-of-adaptive-dynamics-singular-str/convergence-stable-iff-and-gradient.md)
- [Two-host endemic equilibrium global stability](two-host-endemic-equilibrium-global-stability.md)

## Proof depends on

None.

## Expansion

Evolutionary stability requires each player's fitness to have a local maximum at its own resident trait. After host branching, two host strains coexist with one pathogen.

## Sources

- Y. Yang, C. Ma, J. Zu, "Coevolutionary dynamics of host-pathogen interaction with density-dependent mortality", Journal of Mathematical Biology 85 (2022) 15, Theorem 3, <https://doi.org/10.1007/s00285-022-01782-8>, PMCID PMC9309463.
