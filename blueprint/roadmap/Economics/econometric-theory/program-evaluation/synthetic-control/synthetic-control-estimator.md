# Synthetic control estimator under a linear factor model

Units $i = 1, \dots, J+1$ are observed in periods $t = 1, \dots, T$; only unit $1$ is exposed to an intervention, from period $T_0 + 1$ on, with $1 \le T_0 < T$. With potential outcomes $Y^I_{it}$ (with the intervention) and $Y^N_{it}$ (without), the effect is $\alpha_{it} = Y^I_{it} - Y^N_{it}$ and the observed outcome is $Y_{it} = Y^N_{it} + \alpha_{it} D_{it}$ with $D_{it} = 1$ exactly when $i = 1$ and $t > T_0$. The untreated outcomes follow the factor model

$$
Y^N_{it} = \delta_t + \theta_t Z_i + \lambda_t \mu_i + \varepsilon_{it},
$$

with a common factor $\delta_t$, observed covariates $Z_i \in \mathbb{R}^r$ unaffected by the intervention, unknown $1 \times r$ coefficients $\theta_t$, unobserved $1 \times F$ common factors $\lambda_t$, unknown $F \times 1$ loadings $\mu_i$ and mean-zero transitory shocks $\varepsilon_{it}$.

A *synthetic control* is a weight vector $W = (w_2, \dots, w_{J+1})'$ with $w_j \ge 0$ and $\sum_j w_j = 1$. Given $M$ linear combinations $\bar Y_i^{K_m} = \sum_{s=1}^{T_0} k_{ms} Y_{is}$ of pre-intervention outcomes, let $X_1 = (Z_1', \bar Y_1^{K_1}, \dots, \bar Y_1^{K_M})'$ and let $X_0$ be the $k \times J$ matrix of the same characteristics of the control units, $k = r + M$. The weights $W^*$ minimize $\|X_1 - X_0 W\|_V = \sqrt{(X_1 - X_0 W)' V (X_1 - X_0 W)}$ over synthetic controls, for a symmetric positive semidefinite $V$, and the *synthetic control estimator* of $\alpha_{1t}$, $t \in \{T_0 + 1, \dots, T\}$, is

$$
\hat\alpha_{1t} = Y_{1t} - \sum_{j=2}^{J+1} w_j^* Y_{jt}.
$$

Setting $\lambda_t$ constant in $t$ gives the usual difference-in-differences (fixed-effects) model.

## Expansion

Statement prerequisites:

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

Proof prerequisites:

None: this page defines objects and states no result that needs a proof.

## Sources

- A. Abadie, A. Diamond and J. Hainmueller, "Synthetic control methods for comparative case studies: estimating the effect of California's tobacco control program", *Journal of the American Statistical Association* 105(490):493–505, 2010, <https://doi.org/10.1198/jasa.2009.ap08746>: Section 2.2 with equations (1)–(4), and Section 2.3 (implementation).
