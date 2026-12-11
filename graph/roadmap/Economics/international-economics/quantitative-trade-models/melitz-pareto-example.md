# Melitz example with Pareto productivity

The *Melitz–Pareto example* is a world economy with countries $i = 1, \dots, n$, labor endowments $L_i > 0$, wages $w_i > 0$, monopolistic competition with free entry, and Dixit–Stiglitz demand with elasticity $\sigma > 1$.

- **Firms and costs.** A firm of country $i$ has unit labor requirement $\alpha \in (0, \bar\alpha_i]$, drawn from the Pareto density $g_i(\alpha) = \theta\alpha^{\theta-1}/\bar\alpha_i^{\theta}$ with $\theta > 0$. To sell in country $j$ it bears marginal cost $c_{ij}\alpha$, with $c_{ij} = w_i\tau_{ij}$ and $\tau_{ij} \ge 1$, and a fixed cost $\xi_{ij}h_{ij}$, with $\xi_{ij} > 0$ and $h_{ij} = w_i^{\mu}w_j^{1-\mu}$ for $\mu \in [0, 1]$. The fixed cost is the cost of a Cobb–Douglas bundle using a share $\mu$ of labor in $i$ and $1 - \mu$ of labor in $j$.
- **Pricing and sales.** A seller charges $\sigma c_{ij}\alpha/(\sigma - 1)$, with revenue $r_{ij}(\alpha)$ ${}= \bigl(\sigma c_{ij}\alpha/((\sigma - 1)P_j)\bigr)^{1-\sigma}Y_j$ and variable profit $r_{ij}(\alpha)/\sigma$. It sells in $j$ exactly when $\alpha < \alpha^*_{ij}$, where

    $$\alpha^*_{ij} = \frac{(\sigma - 1)P_j}{\sigma c_{ij}}\Bigl(\frac{Y_j}{\sigma\xi_{ij}h_{ij}}\Bigr)^{1/(\sigma-1)} \tag{19}$$

    solves $r_{ij}(\alpha^*_{ij})/\sigma = \xi_{ij}h_{ij}$.

- **Entry.** $N_i > 0$ firms enter in $i$, each hiring $f_i > 0$ units of labor.
- **Aggregates.** With $a_{ij} = \min(\alpha^*_{ij}, \bar\alpha_i)$, imports, the price index, fixed-cost payments and profits are

    $$X_{ij} = N_i\int_0^{a_{ij}}r_{ij}(\alpha)g_i(\alpha)\,d\alpha, \qquad P_j^{1-\sigma} = \sum_iN_i\int_0^{a_{ij}}\Bigl(\frac{\sigma c_{ij}\alpha}{\sigma - 1}\Bigr)^{1-\sigma}g_i(\alpha)\,d\alpha,$$

    $$\Phi_{ij} = N_i\,\xi_{ij}h_{ij}\int_0^{a_{ij}}g_i, \qquad \Pi_i = \sum_j\Bigl(\frac{X_{ij}}{\sigma} - \Phi_{ij}\Bigr),$$

    and $Y_j = \sum_iX_{ij}$, $R_i = \sum_jX_{ij}$.

- **Equilibrium conditions.** Free entry $\Pi_i = w_iN_if_i$. Labor-market clearing

    $$w_iL_i = w_iN_if_i + \frac{\sigma - 1}{\sigma}R_i + \mu\sum_j\Phi_{ij} + (1 - \mu)\sum_k\Phi_{ki}.$$

    The budget identity $Y_i = w_iL_i + \Pi_i - w_iN_if_i$.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)

## Proof depends on

No page: a definition has no proof.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section III.B, pp. 109–110: the setting, $h_{ij} = w_i^\mu w_j^{1-\mu}$, profits $\pi_{ij}$, the cutoff (19) and imports (20), fn. 19–20, and the Pareto density (22), p. 112. The published (19) is written as $\sigma^{\sigma/(1-\sigma)}(\sigma - 1)(P_j/c_{ij})$ $(\xi_{ij}w_i^\mu w_j^{1-\mu}/Y_j)^{1/(1-\sigma)}$, which equals the form above. As on the model page, these equilibrium relations are taken as the definition. The labor-market and budget identities are the ones the source invokes ("using labor market clearing"). Read in the published version.
