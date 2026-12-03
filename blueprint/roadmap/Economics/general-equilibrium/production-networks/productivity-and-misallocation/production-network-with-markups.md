# Production network with markups

An economy has producers $i = 1, \dots, N$ and factors $f = 1, \dots, F$ in inelastic supply $L_f$.

- Real GDP is $Y = \max D(c_1, \dots, c_N)$ for a constant-returns aggregator $D$, subject to the household budget $\sum_i p_i c_i = \sum_f w_f L_f + \sum_i \pi_i$, where $\pi_i$ are producers' profits, rebated lump sum.
- Producer $i$ has a constant-returns technology with unit cost $C_i(p_1, \dots, p_N, w_1, \dots, w_F)/A_i$, where $A_i$ is Hicks-neutral productivity. It sets its price at an exogenous markup over marginal cost, $p_i = \mu_i C_i/A_i$ with $\mu_i \ge 1$, so its profit is $\pi_i = (1 - 1/\mu_i)\, p_i y_i$.
- A *general equilibrium* consists of prices, wages and quantities such that producers minimize costs and charge their markups, final demand maximizes $D$ subject to the budget, and all goods and factor markets clear.

Input-specific and factor-specific tax wedges are represented as markups of additional producers. Factors are treated as producers $N+1, \dots, N+F$ that use no inputs, with prices $p_{N+f} = w_f$.

At an equilibrium, with nominal GDP $\sum_j p_j c_j$:

- *final expenditure shares* are $b_i = p_i c_i/\sum_j p_j c_j$;
- the *revenue-based input-output matrix* is $\Omega_{ij} = p_j x_{ij}/(p_i y_i)$;
- the *cost-based input-output matrix* is $\tilde\Omega_{ij} = \partial \log C_i/\partial \log p_j$, which by Shephard's lemma is $i$'s expenditure on $j$ as a share of its total costs, so that $\tilde\Omega = \operatorname{diag}(\mu)\,\Omega$;
- the *Leontief inverses* are $\Psi = (I - \Omega)^{-1}$ and $\tilde\Psi = (I - \tilde\Omega)^{-1}$;
- the *revenue-based Domar weights* are $\lambda_i = p_i y_i/\sum_j p_j c_j$, and the *cost-based Domar weights* are $\tilde\lambda^{\top} = b^{\top}\tilde\Psi$.

For a factor $f$, write $\Lambda_f$ and $\tilde\Lambda_f$ for these weights. $\Lambda_f$ is the factor's income share in GDP. Goods-market clearing gives $\lambda^{\top} = b^{\top}\Psi$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Sections 2.1–2.2 (set up and input-output definitions), equation (1). Locators are to the revised working paper (NBER Working Paper 24007, revised October 2020), whose text was read; the published numbering was not checked. Pages 8–13.
