# Allen-Arkolakis-Takahashi universal gravity uniqueness

In the class of general-equilibrium gravity models summarized by a trade elasticity and an aggregate supply elasticity, an equilibrium exists and is unique up to scale when the trade elasticity is positive and the supply elasticity is nonnegative, and counterfactual changes depend only on the shocks, the observed trade flows and the two elasticities.

**Setting.** Locations $i,j\in\{1,\dots,N\}$, $N\ge 2$, have bilateral trade frictions $K_{ij}>0$ and supply shifters $C_i>0$. Given origin prices $p_i>0$, flows take the gravity form

$$
X_{ij}=K_{ij}\,p_i^{-\theta}\,P_j^{\theta}\,E_j,\qquad P_j^{-\theta}=\sum_{k=1}^NK_{kj}\,p_k^{-\theta},
$$

as in a [structural gravity system](structural-gravity-system.md) with trade elasticity $\theta$. Aggregate supply is $Q_i=C_i\,(p_i/P_i)^{\psi}$ with supply elasticity $\psi$, income is $Y_i=p_iQ_i$, markets clear, $Y_i=\sum_jX_{ij}$, and trade is balanced, $E_i=Y_i$. An equilibrium is a vector $p\gg 0$ satisfying these conditions; it is unique up to scale if any two equilibria are proportional.

**Theorem (Allen, Arkolakis & Takahashi 2020).** If $\theta>0$ and $\psi\ge0$, an equilibrium exists and is unique up to scale. For positive shocked kernels and supply shifters, and using the same numeraire in both equilibria, proportional changes in prices, incomes and flows are determined by the observed flows, the two elasticities and the shocks. The displayed price-index specification does not cover $\theta=0$.

## Expansion

- Substitute the gravity and supply equations into market clearing and balanced trade to obtain a system in the variables p_i and P_i of the form x equals a sum of kernel-weighted powers of y and vice versa.
- Show existence by a fixed-point argument on the normalized simplex using positivity of K_ij and C_i.
- Prove uniqueness up to scale by bounding the ratio of two candidate solutions through the exponent matrix, whose spectral radius condition holds for $\theta>0$ and $\psi\ge0$.
- Rewrite the system in hat form so that only the specified shocks, observed flow shares and the two elasticities enter, giving the counterfactual result.

## Depends on

- [Structural gravity system of bilateral trade flows](structural-gravity-system.md)

## Proof depends on

None.

## Sources

- [Allen, Arkolakis & Takahashi (2020), Universal gravity, Journal of Political Economy](https://doi.org/10.1086/704385)
