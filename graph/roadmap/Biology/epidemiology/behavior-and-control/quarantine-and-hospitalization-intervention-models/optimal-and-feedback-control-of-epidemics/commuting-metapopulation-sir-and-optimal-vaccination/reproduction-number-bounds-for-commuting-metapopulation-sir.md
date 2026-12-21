# Reproduction-number bounds for the day–night commuting metapopulation SIR model

Consider $K \ge 1$ cities with populations $n_i > 0$ and a row-stochastic commuting matrix $P = (p_{ij})$, where $p_{ij}$ is the fraction of residents of city $i$ who spend the day in city $j$. The infection rates $\beta_i$, recovery rate $\gamma$ and common birth and death rate $\mu$ are nonnegative, with $\gamma + \mu > 0$. Write $S_i,I_i,R_i$ for the susceptible, infectious and recovered fractions of the residents of city $i$.

Let $\alpha(t) \in \{0,1\}$ be a daily periodic switch ($1$ at night, $0$ in the day). With effective daytime populations $P_j^{\mathrm{eff}} = \sum_k p_{kj} n_k$ and effective daytime prevalences $I_j^{\mathrm{eff}} = \frac{1}{P_j^{\mathrm{eff}}}\sum_k p_{kj} I_k n_k$ (taking division by zero to give zero throughout), the model is

$$
\begin{aligned}
S_i' &= \mu - \alpha(t)\beta_i S_i I_i - (1 - \alpha(t)) S_i \sum_{j=1}^K \beta_j p_{ij} I_j^{\mathrm{eff}} - \mu S_i, \\
I_i' &= \alpha(t)\beta_i S_i I_i + (1 - \alpha(t)) S_i \sum_{j=1}^K \beta_j p_{ij} I_j^{\mathrm{eff}} - (\gamma + \mu) I_i, \\
R_i' &= \gamma I_i - \mu R_i,
\end{aligned}
$$

and the simplex given in each city by $S_i,I_i,R_i \ge 0$ and $S_i + I_i + R_i = 1$ is positively invariant. More generally, let $t_0 \le t_1 \le \cdots$ be switching times. On each $[t_k,t_{k+1}]$, require the equations with a constant switch value $a_k \in [0,1]$ and derivatives taken within that interval. Every such solution starting in the simplex at $t_0$ stays in it on every interval.

For any real switch value, the disease-free state $S_i = 1$, $I_i = R_i = 0$ is an equilibrium. In the equation for $I_i'$, the two terms involving infection rates give the new infections and $(\gamma + \mu) I_i$ is the outward transfer. In the time-averaged system, take a constant $\alpha \in [0,1]$ as the fraction of time spent at home. The Jacobians of new infections and outward transfers with respect to the infectious fractions at the disease-free state are respectively

$$
F = \alpha\,\mathrm{diag}(\beta) + (1-\alpha) P\,\mathrm{diag}\!\left(\frac{\beta_j}{P_j^{\mathrm{eff}}}\right) P^\top \mathrm{diag}(n), \qquad V = (\gamma+\mu) I_K,
$$

where $I_K$ is the identity matrix. Here $F$ is entrywise nonnegative and $V$ is a nonsingular M-matrix. The next-generation matrix $N = FV^{-1} = F/(\gamma+\mu)$ has only real eigenvalues and is positively symmetrizable: there are weights $w_i > 0$ with $w_i N_{ij} = w_j N_{ji}$ for all $i,j$.

Let $\mathcal{R}_0^i = \beta_i/(\gamma + \mu)$ be the reproduction number of city $i$ in isolation and $\mathcal{R}_0 = \rho(N)$ the spectral radius of the next-generation matrix.

**Theorem.** The bracketed expression for city $i$ is the sum of row $i$ of $N$, and

$$
\min_{1 \le i \le K} \Big[ \alpha\mathcal{R}_0^i + (1 - \alpha)\sum_{k=1}^K p_{ik}\mathcal{R}_0^k \Big] \ \le\ \mathcal{R}_0 \ \le\ \max_{1 \le i \le K} \Big[ \alpha\mathcal{R}_0^i + (1 - \alpha)\sum_{k=1}^K p_{ik}\mathcal{R}_0^k \Big].
$$

In particular $\min_i \mathcal{R}_0^i \le \mathcal{R}_0 \le \max_i \mathcal{R}_0^i$: commuting cannot push the network threshold outside the range of the isolated cities.

**Theorem (metropolitan area).** Suppose city $1$ is a capital whose residents stay at home, and every other city $i$ sends a fraction $p_{i1}$ to the capital and keeps $p_{ii} = 1 - p_{i1}$. Then

$$
\frac{\xi}{\gamma + \mu} \le \mathcal{R}_0 \le \frac{1}{\gamma + \mu}\Big( \xi + (1 - \alpha)\frac{\beta_1}{P_1^{\mathrm{eff}}}\sum_{i=1}^K n_i p_{i1}^2 \Big), \qquad \xi = \max_{i} \big[ \alpha\beta_i + (1 - \alpha) p_{ii}\beta_i (1 - \delta_{i1}) \big].
$$

Here $\delta_{i1}$ is the Kronecker delta. Let $d_i$ denote the bracketed expression in the definition of $\xi$. In this case the new-infection matrix satisfies

$$
F = \mathrm{diag}(d) + (1-\alpha)\frac{\beta_1}{P_1^{\mathrm{eff}}} u v^\top, \qquad u_i = p_{i1}, \quad v_i = n_i p_{i1}.
$$

## Sources

- M. Soledad Aronna, Lucas Machado Moschen, "Optimal vaccination strategies on networks and in metropolitan areas", Infectious Disease Modelling 9 (2024), 1198–1222, <https://doi.org/10.1016/j.idm.2024.06.007>. Published version of arXiv:2402.00207, cited next; locators there refer to the arXiv version.
- Lucas Machado Moschen, María Soledad Aronna, "Optimal vaccination strategies on networks and in metropolitan areas", arXiv (2024). Theorem 2.1, Corollary 2.1, Theorem 2.2, Lemma A.1, Propositions B.1 and B.2. <https://doi.org/10.48550/arXiv.2402.00207>
