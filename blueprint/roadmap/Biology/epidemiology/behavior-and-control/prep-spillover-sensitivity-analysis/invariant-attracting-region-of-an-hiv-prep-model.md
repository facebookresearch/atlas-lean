# Invariant attracting region of an HIV PrEP model

This page is about where the solutions of a four-group HIV transmission model with PrEP and disease-induced death stay. It asks which bounded region of nonnegative states the flow keeps, and whether every nonnegative solution is drawn into it.

**Setting.** The source's full model tracks susceptible and infected numbers $S_j, I_j$ in four risk groups $j$: men who have sex with men (MSM), high-risk heterosexual females, low-risk heterosexual females and heterosexual males. New susceptibles enter group $j$ at the recruitment rate $\Pi_j$. Susceptibles of group $j$ are infected through a standard-incidence force of infection, reduced by the factor $1 - \varepsilon_j$, where $\varepsilon_j$ is the fraction of group $j$ on PrEP. Everyone dies naturally at rate $\mu > 0$, and infected individuals of group $j$ also die of the disease at rate $\delta_j \ge 0$. All state variables and parameters are nonnegative. The population of group $j$ is $N_j = S_j + I_j$. The symbol $\sum_j$ denotes the sum over the four risk groups $j$, so $N$ is the total population and $\Pi$ is the total recruitment rate. The region $\Omega$ is the set of nonnegative states $(S_j, I_j)$ of all four groups, a subset of $\mathbb R^8$, whose total population $N$ lies between $0$ and $\Pi/\mu$.

**Theorem.** For this full model, which has recruitment rates $\Pi_j$ and also disease-induced death rates $\delta_j \ge 0$, the region $\Omega = \{0 \le N \le \Pi/\mu\}$, with $N = \sum_jN_j$ and $\Pi = \sum_j\Pi_j$, is positively invariant and attracts all nonnegative solutions.

## Depends on

None.

## Proof depends on

None.

## Sources

- Chiara Piazzola, Salman Safdar, Alex Viguerie, Abba B. Gumel, "Analytical and numerical methods for spillover effects in prioritized PrEP for HIV prevention", arXiv (2025). Theorem 2.1 (Section 2). <https://doi.org/10.48550/arXiv.2508.08035>. Published version: Applied Mathematical Modelling 161 (2027), article 117133, <https://doi.org/10.1016/j.apm.2026.117133>; locators above refer to the arXiv version.
