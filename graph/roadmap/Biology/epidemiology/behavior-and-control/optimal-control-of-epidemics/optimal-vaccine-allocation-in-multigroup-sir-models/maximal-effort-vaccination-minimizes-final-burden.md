# Maximal-effort vaccination minimizes final burden

**Model.** A population is split into finitely many groups $i$ of sizes $N_i$, with $\sum_i N_i = 1$ ([model](../model.md)), and compartments $S_i, I_i, R_i$ for people infected while unvaccinated and $S_i^V, I_i^V, R_i^V$ for vaccinated people; initially $S_i + I_i = N_i$ with $S_i, I_i \ge 0$, and the other compartments are empty. [Doses](../../vaccination-priority-in-multi-group-epidemics/doses.md) are given at rate $U_i(t)$ to group $i$, with cumulative doses $W_i(t) = \int_0^t U_i$, and are assigned **at random among the not-yet-vaccinated** members of the group, so susceptibles are vaccinated at rate $U_i(t)\,S_i/(N_i - W_i(t))$ (read as $0$ once the group is exhausted). The [balance laws](../solves.md), in integral form, are

$$\dot S_i = -\sum_j (\beta^1_{ij} I_j + \beta^2_{ij} I_j^V) S_i - \frac{U_i S_i}{N_i - W_i},\qquad \dot S_i^V = -\sum_j (\beta^3_{ij} I_j + \beta^4_{ij} I_j^V) S_i^V + \frac{U_i S_i}{N_i - W_i},$$

$$\dot I_i = \sum_j (\beta^1_{ij} I_j + \beta^2_{ij} I_j^V) S_i - \mu^1_i I_i,\quad \dot I_i^V = \sum_j (\beta^3_{ij} I_j + \beta^4_{ij} I_j^V) S_i^V - \mu^2_i I_i^V,\quad \dot R_i = \mu^1_i I_i,\quad \dot R_i^V = \mu^2_i I_i^V.$$

Vaccination is "locally effective" ([valid model](../valid.md)): $0 \le \beta^4_{ij} \le \beta^2_{ij} \le \beta^1_{ij}$ and $\beta^4_{ij} \le \beta^3_{ij} \le \beta^1_{ij}$, and vaccinated people recover no more slowly, $0 < \mu^1_i \le \mu^2_i$. A policy is [admissible](../admissible.md) when each $U_i$ is bounded, integrable and nonnegative, with $W_i(t) \le N_i$, the balance laws have a unique solution, and $R_i$, $R_i^V$ and $W_i$ have limits as $t \to \infty$. The objective is the weighted final [burden](../burden.md)

$$H(U) = \sum_i p_i\big(R_i(\infty) + \kappa_i R_i^V(\infty)\big), \qquad p_i \ge 0,\ 0 \le \kappa_i \le 1$$

([weights](../weights.md)), covering total infections or deaths, [minimized](../optimal.md) over the [feasible](../feasible.md) policies: the admissible ones with $\sum_i U_i(t) \le A(t)$ (rate capacity) and $\sum_i W_i(t) \le B(t)$ (cumulative supply) for every $t \ge 0$.

**Theorem (maximal effort is optimal).** Suppose an optimal policy exists, and let $\chi$ be a [maximal achievable effort](../effort.md): on $[0, \infty)$, $A, B \ge 0$, $B$ is nondecreasing and differentiable, $\chi$ is bounded and integrable on every $[0, t]$, and, with $X(t) = \int_0^t \chi$,

$$\chi(t) = \begin{cases} A(t) & \text{if } X(t) < B(t), \\ \min(A(t), B'(t)) & \text{if } X(t) \ge B(t). \end{cases}$$

Then there is an optimal policy that uses the full effort, $\sum_i \tilde W_i(t) = \min\big(X(t), 1\big)$ for every $t \ge 0$; and if $\chi$ is continuous at almost every point of $[0, \infty)$, there is an optimal policy whose total rate is $\sum_i \tilde U_i(t) = \chi(t)$ when $X(t) < 1$ and $0$ when $X(t) \ge 1$, for every $t \ge 0$.

## Sources

- M. J. Penn, C. A. Donnelly, "Optimality of maximal-effort vaccination", Bulletin of Mathematical Biology (2023), model (1)–(5) and its reduction to the standard model (Eq 4), optimization problem (6), Theorems 1–3 and Propositions 1–2, <https://doi.org/10.1007/s11538-023-01179-8>, PMCID PMC10290047.
