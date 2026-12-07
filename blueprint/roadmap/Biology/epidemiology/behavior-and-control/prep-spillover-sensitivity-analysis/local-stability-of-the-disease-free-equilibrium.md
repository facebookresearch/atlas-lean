# Local stability of the disease-free equilibrium

This page is about a four-group HIV transmission model with PrEP and disease-induced death. It asks when the state with no infection is locally stable, measured by the control reproduction number built from the model's next-generation matrices.

**Setting.** The source's full model tracks susceptible and infected numbers $S_j, I_j$ in four risk groups $j$: men who have sex with men (MSM), high-risk heterosexual females, low-risk heterosexual females and heterosexual males. New susceptibles enter group $j$ at the recruitment rate $\Pi_j$. Susceptibles of group $j$ are infected through a standard-incidence force of infection, reduced by the factor $1 - \varepsilon_j$, where $\varepsilon_j$ is the fraction of group $j$ on PrEP. Everyone dies naturally at rate $\mu > 0$, and infected individuals of group $j$ also die of the disease at rate $\delta_j \ge 0$. The disease-free equilibrium $\mathcal E_0$ is the state with $S_j = \Pi_j/\mu$ and $I_j = 0$ for every group $j$. At $\mathcal E_0$, $F$ is the nonnegative matrix of new-infection terms in the infected compartments $I_j$, and $V$ is the matrix of the linear transition terms in those compartments. The spectral radius of a matrix is denoted by $\rho$, and the control reproduction number is $\mathbb R_c = \rho(FV^{-1})$.

**Theorem.** For this full model, with control reproduction number $\mathbb R_c = \rho(FV^{-1})$, $\mathcal E_0$ is locally asymptotically stable if $\mathbb R_c < 1$ and unstable if $\mathbb R_c > 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- Chiara Piazzola, Salman Safdar, Alex Viguerie, Abba B. Gumel, "Analytical and numerical methods for spillover effects in prioritized PrEP for HIV prevention", arXiv (2025). Theorem 2.2 (Section 2). <https://doi.org/10.48550/arXiv.2508.08035>. Published version: Applied Mathematical Modelling 161 (2027), article 117133, <https://doi.org/10.1016/j.apm.2026.117133>; locators above refer to the arXiv version.
