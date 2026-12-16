# Armington model

The *Armington model* is a world economy with countries $i = 1, \dots, n$. Each country produces one good, differentiated by country of origin, one-to-one from labor.

- **Endowments and wages.** Country $i$ has an inelastic labor supply $L_i > 0$ and wage $w_i > 0$.
- **Trade costs.** Delivering one unit of country $i$'s good to country $j$ requires shipping $\tau_{ij} \ge 1$ units (iceberg cost). With competitive pricing, its price in $j$ is $w_i\tau_{ij}$.
- **Preferences.** A representative agent in each country $j$ has Dixit–Stiglitz utility over the $n$ goods, with elasticity of substitution $\sigma > 1$. The price index and the value of $j$'s imports from $i$ are

    $$P_j = \Bigl[\sum_{i=1}^n (w_i\tau_{ij})^{1-\sigma}\Bigr]^{1/(1-\sigma)}, \qquad X_{ij} = \Bigl(\frac{w_i\tau_{ij}}{P_j}\Bigr)^{1-\sigma}Y_j, \tag{2, 3}$$

    where $Y_j = \sum_iX_{ij}$ is $j$'s total expenditure.

- **Trade balance.** Trade is balanced, $Y_j = w_jL_j$.
- **Shares and real income.** $\lambda_{ij} = X_{ij}/Y_j$ is the share of $j$'s expenditure on goods from $i$, and $W_j = Y_j/P_j$ is $j$'s real income.
- **States.** A *state* of the model is a family $(w_i, L_i, \tau_{ij}, Y_j, P_j, X_{ij})$ with these properties.

## Depends on

No page: the statement is self-contained.

## Proof depends on

No page: a definition has no proof.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section I, p. 98 (the utility function, the price index (2), the imports (3) and the trade-balance condition $Y_j = w_jL_j$). Read in the published version.
