# Metropolitan-area bounds on R0 for commuting SIR

This page concerns the basic reproduction number of the day–night commuting metapopulation SIR model when the network is a metropolitan area: a capital whose residents stay there, and other cities whose residents either work at home or commute to the capital. It asks for bounds on this threshold in terms of the model parameters.

Consider $K$ cities with populations $n_i$ and a row-stochastic commuting matrix $P = (p_{ij})$, where $p_{ij}$ is the fraction of residents of city $i$ who spend the day in city $j$. Let $\alpha(t) \in \{0,1\}$ be a daily periodic switch ($1$ at night, $0$ in the day). Let $\beta_i > 0$ be the infection rate of city $i$, $\gamma^{-1}$ the average infection period, and $\mu$ the birth rate and natural death rate, the same in each compartment of each city. With effective daytime populations $P_j^{\mathrm{eff}} = \sum_k p_{kj} n_k$ and effective daytime prevalences $I_j^{\mathrm{eff}} = \frac{1}{P_j^{\mathrm{eff}}}\sum_k p_{kj} I_k n_k$, the model is

$$
\begin{aligned}
S_i' &= \mu - \alpha(t)\beta_i S_i I_i - (1 - \alpha(t)) S_i \sum_{j=1}^K \beta_j p_{ij} I_j^{\mathrm{eff}} - \mu S_i, \\
I_i' &= \alpha(t)\beta_i S_i I_i + (1 - \alpha(t)) S_i \sum_{j=1}^K \beta_j p_{ij} I_j^{\mathrm{eff}} - (\gamma + \mu) I_i, \\
R_i' &= \gamma I_i - \mu R_i,
\end{aligned}
$$

and the simplex $\{S_i + I_i + R_i = 1\}$ is positively invariant. Treat $\alpha \in [0,1]$ as the fraction of time spent at home (the time-averaged system). Let $\mathcal{R}_0$ be the next-generation spectral radius of the whole system: $\mathcal{R}_0 = \rho(FV^{-1})$, where $\rho$ is the spectral radius, and $F$ and $V$ are the Jacobians, with respect to $(I_1, \dots, I_K)$ at the disease-free equilibrium $S_i = 1$, $I_i = R_i = 0$, of the new-infection terms $\alpha\beta_i S_i I_i + (1 - \alpha) S_i \sum_j \beta_j p_{ij} I_j^{\mathrm{eff}}$ and of the transfer terms $(\gamma + \mu) I_i$. Let $\delta_{i1}$ be the Kronecker delta: $\delta_{i1} = 1$ if $i = 1$ and $\delta_{i1} = 0$ otherwise. Under the hypothesis below, $p_{11} = 1$, and for $i \ge 2$ the only nonzero entries of row $i$ of $P$ are $p_{i1}$ and $p_{ii}$.

**Theorem (metropolitan area).** Suppose city $1$ is a capital whose residents stay at home, and every other city $i$ sends a fraction $p_{i1}$ to the capital and keeps $p_{ii} = 1 - p_{i1}$. Then
$$
\frac{\xi}{\gamma + \mu} \le \mathcal{R}_0 \le \frac{1}{\gamma + \mu}\Big( \xi + (1 - \alpha)\frac{\beta_1}{P_1^{\mathrm{eff}}}\sum_{i=1}^K n_i p_{i1}^2 \Big), \qquad \xi = \max_{i} \big[ \alpha\beta_i + (1 - \alpha) p_{ii}\beta_i (1 - \delta_{i1}) \big].
$$

## Depends on

- [Basic reproduction number from the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

At the disease-free equilibrium $S_i = 1$, so $V = (\gamma+\mu)I$, and $FV^{-1} = \frac{1}{\gamma+\mu}\big(\alpha\,\mathrm{diag}(\beta) + (1-\alpha) P\, \mathrm{diag}(\beta)\, \mathrm{diag}(P^{\mathrm{eff}})^{-1} P^\top \mathrm{diag}(n)\big)$. This matrix is similar to a symmetric matrix, so its eigenvalues are real. The metropolitan bound comes from splitting $FV^{-1}$ into a diagonal part, which gives $\xi$, and the rank-one contribution of commuting into the capital.

## Sources

- M. Soledad Aronna, Lucas Machado Moschen, "Optimal vaccination strategies on networks and in metropolitan areas", Infectious Disease Modelling 9 (2024), 1198–1222, <https://doi.org/10.1016/j.idm.2024.06.007>. Published version of arXiv:2402.00207, cited next; locators there refer to the arXiv version.
- Lucas Machado Moschen, María Soledad Aronna, "Optimal vaccination strategies on networks and in metropolitan areas", arXiv (2024). Theorem 2.2. <https://doi.org/10.48550/arXiv.2402.00207>
