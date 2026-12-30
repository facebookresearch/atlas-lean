# Competitive equilibrium of the Cobb–Douglas input–output economy

At the log shocks
$\varepsilon_i$, a *competitive equilibrium* consists of prices $p_i$, a wage $h$, consumption
$c_i$ and quantities $\ell_i, x_i, x_{ij}$ such that:
- the household maximizes utility: $c_i \ge 0$, $\sum_i p_i c_i \le h + \sum_i \pi_i$, and
  $A \prod_i c_i'^{1/n} \le A \prod_i c_i^{1/n}$ for every $c' \ge 0$ with
  $\sum_i p_i c_i' \le h + \sum_i \pi_i$, where $\pi_i = p_i x_i - h \ell_i - \sum_j p_j x_{ij}$
  is the profit of sector $i$, so that the household's income is its wage for its unit of labor
  and the sectors' profits;
- each sector maximizes profit:
  $x_i = z_i^{\alpha} \ell_i^{\alpha} \prod_j x_{ij}^{(1-\alpha) w_{ij}}$ with
  $z_i = e^{\varepsilon_i}$, and $\ell_i \ge 0$ and $x_{ij} \ge 0$ maximize
  $p_i z_i^{\alpha} \ell^{\alpha} \prod_j y_j^{(1-\alpha) w_{ij}} - h \ell - \sum_j p_j y_j$
  over all $\ell \ge 0$ and $y_j \ge 0$;
- markets clear: $c_i + \sum_j x_{ji} = x_i$ for every $i$ and $\sum_i \ell_i = 1$.

In the technology, an input $j$ with $w_{ij} = 0$ contributes the factor $x_{ij}^{0} = 1$, even
when $x_{ij} = 0$. With no sectors the labor market cannot clear, since then
$\sum_i \ell_i = 0 \ne 1$, so there is no competitive equilibrium.

## Sources

- introduced here, for the competitive equilibrium of [D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, *The network origins of aggregate fluctuations* (Appendix A)](<https://doi.org/10.3982/ECTA9623>), which is stated there without the household's budget.
