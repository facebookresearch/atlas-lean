# R0 of staged waning immunity and booster schemes

This page asks how the basic reproduction number of the staged waning-immunity model depends on booster vaccination. It compares boosting the partly immune stages with boosting only the least-immune stage.

**Model.** Split the susceptible class of an SIRS-type model into immunity stages $S_0, S_1, \dots, S_n$, from maximal immunity ($S_0$, entered at recovery or vaccination) to none ($S_n$, entered at birth), with transmission rates $0 \le \beta_0 \le \beta_1 \le \dots \le \beta_n$ and $\beta_0 < \beta_n$. $S_i$ is the fraction of the population in stage $i$ and $I$ the fraction of infectives. Immunity wanes stage by stage at rate $\delta$; infectives recover at rate $r$ straight into $S_0$; births and deaths occur at equal rate $\mu$; and a fraction $p_i \in [0,1]$ of stage $i$ is boosted at rate $\omega$ back into $S_0$ ($p_0 = 0$). With $\omega_i = p_i\omega$, $\delta_i = (1-p_i)\delta$ and the normalization $\sum_i S_i + I = 1$,

$$
\begin{aligned}
\dot S_0 &= \sum_{i=1}^n \omega_i S_i - \delta S_0 + rI - \beta_0 I S_0 - \mu S_0,\\
\dot S_i &= -\omega_i S_i + \delta_{i-1}S_{i-1} - \delta_i S_i - \beta_i I S_i - \mu S_i, \qquad 0 < i < n,\\
\dot S_n &= \mu - \omega_n S_n + \delta_{n-1}S_{n-1} - \beta_n I S_n - \mu S_n,\\
\dot I &= I\sum_{i=0}^n \beta_i S_i - (r+\mu) I .
\end{aligned}
$$

Here $\sum_{i=1}^n$ and $\sum_{i=0}^n$ denote sums over $i = 1, \dots, n$ and over $i = 0, \dots, n$, and $\sum_i$ is short for $\sum_{i=0}^n$. $\dot S_i$ and $\dot I$ are time derivatives. The feasible region is the set of states with every $S_i \ge 0$, $I \ge 0$ and $\sum_i S_i + I = 1$.

Two booster schemes are compared: (A) boosting any stages except the last ($p_n = 0$), and (B) boosting only the least-immune stage ($p_i = 0$ for $i < n$, $\omega_n > 0$).

The disease-free equilibrium is the equilibrium with $I = 0$ in the feasible region, and $S_{i,D}$ denotes its value of $S_i$. $R_0$ denotes the basic reproduction number of the model.

**Theorem.** For the general model the disease-free equilibrium $(S_{i,D})$ is unique and explicit, and it is asymptotically stable if $\sum_i \beta_i S_{i,D} < r + \mu$ and unstable if $\sum_i\beta_i S_{i,D} > r + \mu$, so
$$
R_0 = \frac{\sum_{i=0}^n \beta_i S_{i,D}}{r + \mu}.
$$
Under scheme A the disease-free state is $S_n = 1$ for any coverages, and $R_0 = \beta_n/(r+\mu)$, independent of the $p_i$. Under scheme B, $R_0$ is strictly decreasing in $\omega_n$ and strictly below $\beta_n/(r+\mu)$ for every $\omega_n > 0$. For small $\delta$,
$$
R_0 \approx \frac{\omega_n\beta_0 + \mu\beta_n}{(\omega_n + \mu)(r + \mu)} .
$$
So, at fixed vaccination rate, boosting individuals who have fully lost immunity is the only targeting of these two that lowers the threshold quantity.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Proof sketch

The disease-free state solves a linear system whose solution by Cramer's rule is a product formula in the $\delta_i$ and the diagonal entries, with the free constant fixed by normalization. Linearizing $\dot I$ at the disease-free state gives the single growth rate $\sum_i\beta_i S_{i,D} - (r+\mu)$, which yields the threshold and $R_0$. Under scheme A no flow leaves $S_n$ except by death, so $S_{n,D} = 1$. Under scheme B the bound $\sum_i \beta_i S_{i,D} < \beta_n$ uses $\beta_i \le \beta_n$ with strict inequality on the mass moved to $S_0$; as $\delta \to 0$ the mass sits on $S_0$ and $S_n$ in proportions $\omega_n : \mu$.

## Sources

- Shoshana Elgart, "A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity", *Journal of Mathematical Biology* 87 (2023), 61, <https://doi.org/10.1007/s00285-023-01994-6>. Preprint version: arXiv:2109.05605 (2021), Section 3, Theorem 3.2 (a)-(d), <https://doi.org/10.48550/arXiv.2109.05605>.
