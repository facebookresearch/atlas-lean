# Dynamic economy with endogenous production networks

Time is discrete, $t = 1, 2, \dots$, and product $t$ arrives at time $t$. At time $t$ the economy is an [economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md) with industries $N_t = \{1, \dots, t\}$ and wage $1$. Its primitives are as follows.

- **Technology (Assumption 1′).** Industry $i \le t$ chooses suppliers $S_i(t) \subseteq N_t$. It has a [Cobb–Douglas technology with Hicks-neutral productivity](../endogenous-production-networks/cobb-douglas-technology-with-hicks-neutral-productivity.md) with exponents $\alpha_{ij} > 0$ ($i, j \ge 1$, fixed over time) and productivities $A_i(S_i, t) > 0$. Write $a_i(S_i, t) = \log A_i(S_i, t)$.
- **Distortions (Assumption 3).** Industry $i$ has a distortion $\mu_i \ge 0$, constant over time, with $\sup_i \mu_i \le \mu_0 < \infty$, and a rebate share $\lambda_i \in [0, 1]$.
- **Preferences (Assumption 2′).** Weights $\beta_i \ge 0$ satisfy $\sum_{i \ge 1} \beta_i = 1$. With $b_t = \sum_{i \le t} \beta_i > 0$, time-$t$ utility is

    $$u_t(C_1, \dots, C_t) = \Bigl[\prod_{i \le t} \Bigl(\frac{\beta_i}{b_t}\Bigr)^{-\beta_i} \prod_{i \le t} C_i^{\beta_i}\Bigr]^{1/b_t},$$

    with $0^0 = 1$.

- **Input shares (Assumption 5).** There is $\theta < 1$ with $\sum_{j \ge 1} \alpha_{ij} \le \theta$ for every $i$. For every $\epsilon > 0$ there is $T$ with $\sum_{j \ge T} \alpha_{ij} \le \epsilon$ for every $i$.

At each time $t$ the economy is in an equilibrium of its time-$t$ economy, with prices $P_i(t)$, log prices $p_i(t) = \log P_i(t)$, network $S(t)$ and quantities $C_i(t), Y_i(t), X_{ij}(t), L_i(t)$. *Nominal GDP* is

$$Y^N(t) = \sum_{i \le t} P_i(t) C_i(t),$$

the household's income, labor plus rebates. The *log ideal price index* is $\pi(t) = \sum_{i \le t} (\beta_i / b_t)\, p_i(t)$. *Real GDP* is

$$Y(t) = Y^N(t)\, e^{-\pi(t)},$$

which equals the household's maximized time-$t$ utility. The *asymptotic growth rate* is

$$g^* = \lim_{t \to \infty} \frac{\log Y(t)}{t},$$

when this limit exists.

The source writes all times as one economy with a countable set of goods, and lets households evaluate time-$t$ utilities by a discounted sum. Production and prices at time $t$ depend only on the time-$t$ economy, because adopting suppliers is costless. This page takes the exponents $\alpha_{ij}$ positive, as the Cobb–Douglas page does.

## Depends on

- [Economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md)
- [Cobb–Douglas technology with Hicks-neutral productivity](../endogenous-production-networks/cobb-douglas-technology-with-hicks-neutral-productivity.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 5.1, Assumptions 1′, 2′, 3 and 5, nominal and real GDP (13), the asymptotic growth rate and footnotes 22–24, pp. 52–55.
