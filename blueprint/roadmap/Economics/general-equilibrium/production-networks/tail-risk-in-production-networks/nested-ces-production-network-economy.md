# Nested CES production network economy

There are $N$ production units, each producing a distinct good. The number $N$ is positive. Unit $i$ has the CES production function

$$Y_i = \zeta\, Z_i\, L_i^{1-\alpha} \Bigl(\sum_j A_{i,j}^{1/\sigma_i} X_{i,j}^{(\sigma_i - 1)/\sigma_i}\Bigr)^{\alpha\sigma_i/(\sigma_i - 1)}, \qquad \zeta = (1 - \alpha)^{-(1-\alpha)} \alpha^{-\alpha},$$

where $Y_i$ is its output, $Z_i > 0$ its productivity, $L_i$ its labor, $X_{i,j}$ its use of good $j$, $A_{i,j} \ge 0$ with $\sum_j A_{i,j} = 1$, $0 < 1 - \alpha \le 1$ is the labor share and $\sigma_i > 0$ the elasticity of substitution among material inputs (Cobb–Douglas when $\sigma_i = 1$). When the elasticity is greater than one, or is less than one and every positive-weight input is strictly positive, the material aggregator is the power-sum in the display, with only positive-weight inputs entering the sum. When $\sigma_i < 1$, a zero positive-weight input gives a zero material aggregator. When $\sigma_i = 1$, the material aggregator is $\prod_{j : A_{i,j} > 0} (X_{i,j}/A_{i,j})^{A_{i,j}}$. When $\alpha = 0$, production is $Z_i L_i$. A representative consumer supplies one unit of labor inelastically and has utility $U(C_1, \dots, C_N) = \prod_i C_i^{\beta_i}$ with $\beta_i \ge 0$ and $\sum_j \beta_j = 1$. Utility uses the real-power convention $0^0 = 1$.

A _competitive equilibrium_ is a set of prices $P_1, \dots, P_N$ and wage $W$ and quantities $Y_i$, $X_{i,j}$, $C_i$, $L_i$ such that each unit maximizes its profit $P_i Y_i - W L_i - \sum_j P_j X_{i,j}$ and the consumer maximizes utility, all taking prices as given, and markets clear: $Y_i = C_i + \sum_j X_{j,i}$ for every good and $\sum_i L_i = 1$. Prices, wage and quantities are nonnegative. Each unit's output equals its CES production function given its labor and material inputs, and each unit maximizes profit over all nonnegative labor and material inputs. This formulation includes all firm profits in the representative consumer’s budget, in addition to the wage. The consumer maximizes utility over all nonnegative bundles satisfying $\sum_i P_i C_i \le W + \sum_i (P_i Y_i - W L_i - \sum_j P_j X_{i,j})$.

Section 2.1 of the source derives a recursion for log prices and a formula for log GDP, and its Lemma 1 describes the limit of log prices under large shocks; this page states no such result.

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 2 (the production functions (1), preferences (2), the competitive equilibrium and the price recursion (3)–(4)) and Section 3.1 (the polar representation (5) and Lemma 1). Locators are to the published article: pages 2093–2095.
