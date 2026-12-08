# Distorted equilibrium

An economy has $S$ intermediate sectors and labor supply $L > 0$.

- *Final good.* It is produced competitively as $Y = F(Y_1, \dots, Y_S)$, where $F$ is differentiable, homogeneous of degree one, strictly increasing and concave. Its price is one.
- *Sectors.* Sector $i$ produces $Q_i = z_iF_i(L_i, M_{i1}, \dots, M_{iS})$ with $z_i > 0$. Each $F_i$ is continuously differentiable, homogeneous of degree one and concave.
- *Distortions.* Fix distortions $\chi_{ij} \ge 0$. The producer of good $i$ faces shadow prices $W$ for labor and $(1 + \chi_{ij})P_j$ for good $j$.

A *distorted equilibrium* consists of prices $P_i$, a wage $W > 0$, and allocations $Q_i, L_i, M_{ij}, Y_i, Y$ and $C$ such that:

1. $P_i = \mathcal C_i(W, P)$, the minimum of $\sum_j(1 + \chi_{ij})P_jm_{ij} + W\ell_i$ subject to $z_iF_i(\ell_i, m_i) \ge 1$, and $L_i = Q_i\ell^*_i$, $M_{ij} = Q_im^*_{ij}$ for a minimizer $(\ell^*_i, m^*_i)$;
2. $\partial F/\partial Y_i = P_i$;
3. $Q_j = Y_j + \sum_i M_{ij}$ and $L = \sum_i L_i$;
4. consumption is labor income, $C = WL$. The payments $\sum_{i,j}\chi_{ij}P_jM_{ij}$ associated with the distortions are not rebated: they equal $Y - WL$.

**Derived objects.** When every $Q_i > 0$, write:

- the expenditure shares $\omega_{ij} = P_jM_{ij}/(P_iQ_i)$ and $\omega^L_i = WL_i/(P_iQ_i)$, collected in $\Omega = (\omega_{ij})$, and the final shares $\beta_j = P_jY_j/Y$;
- the sales vector $\gamma_i = P_iQ_i/(WL)$;
- the production elasticities $\sigma_{ij} = \partial\ln F_i/\partial\ln M_{ij}$ and $\sigma^L_i = \partial\ln F_i/\partial\ln L_i$ at the equilibrium inputs, collected in $\Sigma = (\sigma_{ij})$;
- the *influence* vector $\mu^{\top} = \beta^{\top}(I - \Sigma)^{-1}$, when the inverse exists, and the *distortion centrality* $\xi_i = \mu_i/\gamma_i$;
- the *input-output demand matrix* $\hat\Omega = (\hat\omega_{ij})$ with $\hat\omega_{ij} = M_{ij}/Q_j$, and the final demand shares $\hat\omega^F_j = Y_j/Q_j$.

The last clause of condition 4 follows from the others: unit cost equals price, so $P_iQ_i = \sum_j(1 + \chi_{ij})P_jM_{ij} + WL_i$. Summing over $i$ and using $\sum_jP_jQ_j = Y + \sum_{i,j}P_jM_{ij}$ gives it.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section II, equations (2)–(4) and Definition 1 (pp. 1889–1892); Section II.B (p. 1893) and Definition 2 (p. 1894); Section IV.A, the input-output demand matrix (p. 1908).
