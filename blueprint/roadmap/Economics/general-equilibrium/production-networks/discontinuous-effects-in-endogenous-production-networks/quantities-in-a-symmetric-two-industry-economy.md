# Quantities in a symmetric two-industry economy

Consider an economy with [restricted supplier sets](../endogenous-production-networks/equilibrium-prices-with-restricted-supplier-sets.md) with two industries, set up as follows.

- **Technology.** Cobb–Douglas, with $\alpha_{12} = \alpha_{21} = \frac12$. Industries cannot use their own output: $\mathcal S_1 = \{\emptyset, \{2\}\}$ and $\mathcal S_2 = \{\emptyset, \{1\}\}$, so the exponents $\alpha_{11}, \alpha_{22} \in (0, \frac12)$ play no role.
- **Preferences.** The household's utility is $\log C_1 + \log C_2$.
- **Distortions.** $\mu_1 = \mu_2 = \mu_0 \ge 0$ and $\lambda_1 = \lambda_2 = 1$.

Consider an equilibrium with equal prices $P_1 = P_2 = P$.

**Theorem.**

1. If the equilibrium network is $(\emptyset, \emptyset)$ and $A_1(\emptyset) = A_2(\emptyset) = A$, then the equilibrium quantities are uniquely

    $$L_i = \tfrac12, \qquad X_{12} = X_{21} = 0, \qquad Y_i = C_i = \tfrac{A}{2}.$$

2. If the equilibrium network is $(\{2\}, \{1\})$, then the equilibrium quantities are uniquely

    $$L_i = \tfrac12, \qquad X_{12} = X_{21} = \frac{1}{2P}, \qquad Y_i = \frac{1 + \mu_0}{P}, \qquad C_i = \frac{1 + 2\mu_0}{2P}.$$

Conversely, at prices and networks satisfying contestability and cost minimization, these quantities complete an equilibrium.

**Proof.** The household maximizes $\log C_1 + \log C_2$ subject to $P(C_1 + C_2) \le Y^N$, where $Y^N = 1 + \frac{\mu_0}{1 + \mu_0} P (Y_1 + Y_2)$ is labor income plus rebates. Its unique optimum is $C_1 = C_2 = Y^N/(2P)$. With $\lambda_i = 1$, market clearing reads $C_i + X_{ji} = Y_i$ and $L_1 + L_2 = 1$.

1. With $S_i = \emptyset$, $F_i = A L_i$. The unique cost-minimizing plan for output $Y_i$ is $L_i = Y_i/A$, $X_i = 0$. Market clearing gives $C_i = Y_i$, so $PY_1 = PY_2 = Y^N/2$. Substituting into $Y^N$ gives $PY_i = \frac12 + \frac{\mu_0}{1 + \mu_0} PY_i$, so $PY_i = \frac{1 + \mu_0}{2}$. Contestability gives $P = (1 + \mu_0)/A$, hence $Y_i = C_i = A/2$ and $L_i = \frac12$.
2. With $S_1 = \{2\}$, $F_1 = 2A_1(\{2\}) \sqrt{L_1 X_{12}}$, and symmetrically for industry 2.
    - *Cost minimization.* For output $Y_1 > 0$, minimizing $L_1 + P X_{12}$ subject to $L_1 X_{12} = Y_1^2 / (4 A_1(\{2\})^2)$ has the unique solution $L_1 = \frac12 K_1 Y_1$, $X_{12} = \frac12 K_1 Y_1 / P$, with $K_1$ the unit cost. For $Y_1 = 0$ the unique plan is $L_1 = X_{12} = 0$, and the same formulas hold.
    - *Contestability* gives $K_i = P/(1 + \mu_0)$. So, with revenues $R_i = PY_i$, $L_i = R_i/(2(1+\mu_0))$ and $X_{ji} = Y_j/(2(1 + \mu_0))$.
    - *Goods market.* Multiplying the goods market condition by $P$ gives $R_i - R_j/(2(1+\mu_0)) = Y^N/2$ for $\{i, j\} = \{1, 2\}$. Subtracting the two equations gives $(R_1 - R_2)\bigl(1 + \frac{1}{2(1+\mu_0)}\bigr) = 0$, so $R_1 = R_2 = R$. Then $R - \frac{R}{2(1+\mu_0)} = \frac12 + \frac{\mu_0}{1+\mu_0} R$, that is, $\frac{R}{2(1 + \mu_0)} = \frac12$, so $R = 1 + \mu_0$.
    - Hence $Y_i = (1 + \mu_0)/P$, $L_i = \frac12$, $X_{ji} = 1/(2P)$, $Y^N = 1 + 2\mu_0$ and $C_i = (1 + 2\mu_0)/(2P)$.

In both cases the derivation determines every quantity. Conversely, the stated quantities satisfy the household's optimality, cost minimization and market clearing, labor included. ∎

## Depends on

- [Equilibrium prices with restricted supplier sets](../endogenous-production-networks/equilibrium-prices-with-restricted-supplier-sets.md)

## Proof depends on

- [Unit cost of a Cobb–Douglas technology](../endogenous-production-networks/unit-cost-of-a-cobb-douglas-technology.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Examples 1 and 2, the two-industry economies and their equilibrium consumption levels, pp. 44–45 and 48–49.
