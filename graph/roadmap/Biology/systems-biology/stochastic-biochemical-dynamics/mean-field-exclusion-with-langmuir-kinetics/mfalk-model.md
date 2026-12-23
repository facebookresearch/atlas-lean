# MFALK vector field

Let $n \ge 0$ and fix nonnegative [MFALK rates](mfalk-rates.md): forward and backward rates $\lambda_i, \gamma_i$ on bonds $0,\ldots,n$, and attachment and detachment rates $\beta_i, \alpha_i$ at sites $1,\ldots,n$. Write $x_i$ for the occupancy at site $i$. The physical states form the unit cube $C^n=[0,1]^n$, but the vector field $F$ is defined for every $x \in \mathbb R^n$. The equations of motion are $\dot x=F(x)$.

For $n \ge 2$ the interior equations are

$$\dot x_i = \lambda_{i-1}x_{i-1}(1-x_i) + \gamma_i x_{i+1}(1-x_i) + \beta_i(1-x_i) - \lambda_i x_i(1-x_{i+1}) - \gamma_{i-1}x_i(1-x_{i-1}) - \alpha_i x_i$$

for $1 < i < n$, with

$$\dot x_1 = \lambda_0(1-x_1) + \gamma_1x_2(1-x_1) + \beta_1(1-x_1) - \lambda_1x_1(1-x_2) - \gamma_0x_1 - \alpha_1x_1,$$

$$\dot x_n = \lambda_{n-1}x_{n-1}(1-x_n) + \gamma_n(1-x_n) + \beta_n(1-x_n) - \lambda_nx_n - \gamma_{n-1}x_n(1-x_{n-1}) - \alpha_nx_n .$$

For $n=1$ both reservoirs act on the same site:

$$\dot x_1 = (\lambda_0+\gamma_1+\beta_1)(1-x_1) - (\gamma_0+\lambda_1+\alpha_1)x_1.$$

For $n=0$ there are no equations.

## Sources

- Zarai Y, Margaliot M, Tuller T, "A deterministic mathematical model for bidirectional excluded flow with Langmuir kinetics", PLoS One (2017), Section 1, Eqs. (1)–(3); Section 2, Propositions 1–3 and Corollary 1, <https://doi.org/10.1371/journal.pone.0182178>, PMCID PMC5568237.
