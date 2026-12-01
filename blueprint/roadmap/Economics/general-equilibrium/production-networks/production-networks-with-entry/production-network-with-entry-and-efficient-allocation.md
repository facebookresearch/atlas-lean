# Production network with entry and its efficient allocation

There are firms $N = \{1, \dots, n\}$, each producing a differentiated good used as an intermediate input or consumed by a representative household, which supplies one unit of labor inelastically and has utility

$$C = \Bigl(\sum_{j=1}^n \beta_j^{1/\sigma} c_j^{(\sigma - 1)/\sigma}\Bigr)^{\sigma/(\sigma - 1)}, \qquad \sigma > 1,\ \beta_j \ge 0.$$

Firm $j$ operates, $\theta_j = 1$, only by employing $f_j \ge 0$ units of labor as a fixed cost; otherwise $\theta_j = 0$. Operating, it turns labor $l_j$ and intermediate inputs $x_j = (x_{1j}, \dots, x_{nj})$ into

$$y_j = \frac{A}{\alpha_j^{\alpha_j}(1 - \alpha_j)^{1 - \alpha_j}}\, z_j\, \theta_j \Bigl(\sum_{i=1}^n \Omega_{ij}^{1/\varepsilon_j} x_{ij}^{(\varepsilon_j - 1)/\varepsilon_j}\Bigr)^{\frac{\varepsilon_j}{\varepsilon_j - 1}\alpha_j} l_j^{1 - \alpha_j}$$

units of good $j$, where $\Omega_{ij} \ge 0$ is the intensity of input $i$, with $\sum_i \Omega_{ij} > 0$ for every $j$, $\varepsilon_j > 1$, $0 < 1 - \alpha_j < 1$, $A, z_j > 0$ are aggregate and firm-specific productivities. The constant $\alpha_j^{\alpha_j}(1 - \alpha_j)^{1 - \alpha_j}$ is a normalization. The matrix $\Omega$ is the network of potential connections; the connection $(i, j)$ is *active* when $\Omega_{ij} > 0$ and both $i$ and $j$ operate.

An allocation is *efficient* if it solves the planner's problem: maximize $C$ over $c, x, l \ge 0$ and $\theta \in \{0, 1\}^n$ subject to $c_j + \sum_k x_{jk} \le y_j$ for every good $j$ and $\sum_j l_j + \sum_j \theta_j f_j \le 1$.

Lemmas 1 and 2 of the source characterize the labor productivities and GDP of the efficient allocation for a fixed operating vector; this page states no such result.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Taschereau-Dumouchel, "Cascades and fluctuations in an economy with an endogenous production network", *Review of Economic Studies* 93(2):1354–1392, 2026 (advance access 22 May 2025), <https://doi.org/10.1093/restud/rdaf036>: Section 2 (preferences (1), fixed costs, the production function (2), potential and active connections, operating cycles) and Section 3 (the planner's problem (3)–(5) and Lemmas 1 and 2).
