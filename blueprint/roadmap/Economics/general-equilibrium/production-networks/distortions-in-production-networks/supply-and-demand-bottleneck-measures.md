# Supply and demand bottleneck measures

In the Cobb–Douglas economy of [Cobb–Douglas prices with distortions](cobb-douglas-prices-with-distortions.md), with $a = \mathbf 1$ and distortions $\varphi$, define the *supply* and *demand bottleneck measures* of sector $i$:

$$b^S_i = \alpha^{\top}\bigl[\operatorname{diag}(\varphi)^{-1} - G^{\top}\operatorname{diag}(\mathbf 1 - \alpha)\bigr]^{-1}e_i, \qquad b^D_i = v^{\top}\bigl[\operatorname{diag}(\varphi)^{-1} - G^{\top}\operatorname{diag}(\mathbf 1 - \alpha)\bigr]^{-1}e_i,$$

assuming the inverse exists.

**Theorem.** In every state,

$$\chi_i = \frac{\partial\log\Lambda}{\partial\log\varphi_i} = \frac{1}{\varphi_i}\,\Lambda^{-1}\,b^S_i\,b^D_i, \qquad \frac{\partial\log A}{\partial\log\varphi_i} = \beta_i - \chi_i.$$

## Depends on

- [Cobb–Douglas prices with distortions](cobb-douglas-prices-with-distortions.md)

## Proof depends on

- [Cobb–Douglas aggregation with distortions](cobb-douglas-aggregation-with-distortions.md)

## Proof sketch

A proof must:

- solve the Cobb–Douglas equilibrium for sectoral sales at arbitrary $\varphi$. Sales satisfy a linear system whose matrix is

    $$\operatorname{diag}(\varphi)^{-1} - G^{\top}\operatorname{diag}(\mathbf 1 - \alpha),$$

    up to scaling, with the household's shares $v$ on the right side;

- express labor income, and hence $\Lambda$ through the labor condition, as a $b^S$-weighted sum;
- differentiate in $\log\varphi_i$, using the derivative of a matrix inverse, to obtain the product $b^S_ib^D_i$;
- obtain the $A$ formula by differentiating $\log A = \log(W/P_C) - \log\Lambda$ (from the definitions in [efficiency and labor wedges](efficiency-and-labor-wedges.md) and the labor condition) together with $\partial\log(W/P_C)/\partial\log\varphi_i = \beta_i$ from [Cobb–Douglas aggregation with distortions](cobb-douglas-aggregation-with-distortions.md).

## Sources

- S. Bigio and J. La'O, "Distortions in production networks", *The Quarterly Journal of Economics* 135(4):2187–2253, 2020, <https://doi.org/10.1093/qje/qjaa018>: Section 5.2, equations (21)–(22) and Proposition 5. Locators are to the working paper of April 22, 2020, whose text was read, with page numbers as printed; the published numbering was not checked. Pages 23–24.
