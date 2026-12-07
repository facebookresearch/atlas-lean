# Global stability of the disease-free equilibrium

This page is about a four-group HIV transmission model with PrEP in the special case with no disease-induced death. It asks when every solution in a region of bounded susceptible numbers goes to the state with no infection.

**Setting.** The source's model tracks susceptible and infected numbers $S_j, I_j$ in four risk groups $j$: men who have sex with men (MSM), high-risk heterosexual females, low-risk heterosexual females and heterosexual males. The state $X$ is the vector of all eight numbers $S_j, I_j$. New susceptibles enter group $j$ at the recruitment rate $\Pi_j$. Susceptibles of group $j$ are infected through a force of infection reduced by the factor $1 - \varepsilon_j$, where $\varepsilon_j$ is the fraction of group $j$ on PrEP. Everyone dies naturally at rate $\mu > 0$, and infected individuals of group $j$ die of the disease at rate $\delta_j \ge 0$. The population of group $j$ is $N_j = S_j + I_j$. The total population $N$ is the sum of the four $N_j$, and the total recruitment rate $\Pi$ is the sum of the four $\Pi_j$. The region $\Omega$ is the set of nonnegative states $X$ with $0 \le N \le \Pi/\mu$. The disease-free equilibrium $\mathcal E_0$ is the state with $S_j = \Pi_j/\mu$ and $I_j = 0$ for every $j$. At $\mathcal E_0$, $F$ is the nonnegative matrix of new-infection terms in the infected compartments, and $V$ is the matrix of the linear transition terms in those compartments. The control reproduction number is $\mathbb R_c = \rho(FV^{-1})$, where $\rho$ is the spectral radius. With $\delta_j = 0$ for all $j$, $N_j(t) \to \Pi_j/\mu$. The limiting autonomous system is the model in which $N_j$ is fixed to $\Pi_j/\mu$ for all $j$.

**Theorem.** In the limiting autonomous system with $\delta_j = 0$ for all $j$, $\mathcal E_0$ is globally asymptotically stable in $\Omega^* = \{X \in \Omega : S_j \le \Pi_j/\mu \text{ for all } j\}$ whenever $\hat{\mathbb R}_c < 1$, where $\hat{\mathbb R}_c$ is $\mathbb R_c$ evaluated at $\delta_j = 0$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Local stability of the disease-free equilibrium](local-stability-of-the-disease-free-equilibrium.md)
- [Invariant attracting region of an HIV PrEP model](invariant-attracting-region-of-an-hiv-prep-model.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Local stability of the disease-free equilibrium](local-stability-of-the-disease-free-equilibrium.md)

## Sources

- Chiara Piazzola, Salman Safdar, Alex Viguerie, Abba B. Gumel, "Analytical and numerical methods for spillover effects in prioritized PrEP for HIV prevention", arXiv (2025). Theorem B.1 (Supplementary Material, Section B). <https://doi.org/10.48550/arXiv.2508.08035>. Published version: Applied Mathematical Modelling 161 (2027), article 117133, <https://doi.org/10.1016/j.apm.2026.117133>; locators above refer to the arXiv version.
