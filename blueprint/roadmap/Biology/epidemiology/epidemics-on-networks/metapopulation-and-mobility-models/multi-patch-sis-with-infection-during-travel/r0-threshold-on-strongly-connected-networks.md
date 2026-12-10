# R0 threshold on strongly connected networks

This page concerns a multi-region SIS model with infection during travel, when every region can be reached from every other region. It asks how the basic reproduction number decides the long-term fate of the disease.

Consider $n \ge 2$ regions $\Omega = \{1,\dots,n\}$. In region $j$ let $N_j$ be the total population and $I_j$ the infectives, with recruitment $A_j > 0$, death rate $d_j > 0$, recovery $\delta_j \ge 0$ and contact rate $\beta_j > 0$ (standard incidence). Individuals (susceptible and infective alike) leave region $k$ for region $j$ at per-capita rate $\alpha_{jk} \ge 0$, travel for time $\tau_{jk} \ge 0$ without births or deaths, and during the journey follow SIS dynamics with contact rate $\beta^T_{jk}$ and recovery $\delta^T_{jk}$ (with $\beta^T_{jk} \ne \delta^T_{jk}$). With $l_j = \sum_k \alpha_{kj}$, solving the travel stage along characteristics gives the delay system

$$\dot N_j = A_j - (d_j + l_j) N_j + \sum_{k} \alpha_{jk} N_k(t - \tau_{jk}),$$

$$\dot I_j = I_j\Bigl(\beta_j - d_j - \delta_j - l_j - \beta_j \frac{I_j}{N_j}\Bigr) + \sum_k \frac{\alpha_{jk} e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}} I_k(t - \tau_{jk})}{1 + \frac{e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}} - 1}{\beta^T_{jk} - \delta^T_{jk}}\, \beta^T_{jk}\, \frac{I_k(t - \tau_{jk})}{N_k(t - \tau_{jk})}}.$$

The next-generation matrix is

$$M = \operatorname{diag}\Bigl(\frac{\beta_j}{d_j + \delta_j + l_j}\Bigr) + \Bigl(\frac{\alpha_{jk}\, e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}}}{d_k + \delta_k + l_k}\Bigr)_{j,k}, \qquad \mathcal R_0 = \rho(M),$$

so the basic reproduction number $\mathcal R_0$ is the spectral radius $\rho(M)$ of $M$. Let $N^+$ be the positive equilibrium of the $N$-subsystem, that is, the positive vector with $0 = A_j - (d_j + l_j) N^+_j + \sum_k \alpha_{jk} N^+_k$ for every $j$ (see [Global stability of total population with travel](global-stability-of-total-population-with-travel.md)). Then $(N^+, 0)$ is the disease-free equilibrium. An endemic equilibrium is an equilibrium $(N^+, I^+)$ with $I^+ = (I_1^+,\dots,I_n^+)$ and some $I_j^+ > 0$. The matrix $(\alpha_{jk})$ is irreducible exactly when the transportation network is strongly connected, so every region can be reached from every other region by a chain of transport connections. Initial data have some infection when the initial infective history is not identically zero.

**Theorem.** If the matrix $(\alpha_{jk})$ is irreducible, then for $\mathcal R_0 \le 1$ the disease-free equilibrium $(N^+, 0)$ is globally asymptotically stable, and for $\mathcal R_0 > 1$ a unique endemic equilibrium with all $I_j^+ > 0$ is globally asymptotically stable for all initial data with some infection.

## Expansion

Along $N^+$ the infective equations are asymptotically autonomous. The limit system is cooperative and strictly sublinear, so the Zhao–Jing threshold theorem gives a dichotomy. The sign of the spectral bound of the linearisation agrees with the sign of $\mathcal R_0 - 1$ by the next-generation argument.

## Sources

- Y. Nakata, G. Röst, "Global analysis for spread of infectious diseases via transportation networks", *Journal of Mathematical Biology* (2015), Theorem 5.4, <https://doi.org/10.1007/s00285-014-0801-z> (PMC7080142).
