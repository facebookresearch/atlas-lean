# Multi-sector Ricardian trade model with Roy labor supply

There are $N$ countries and $S$ sectors. Each sector is an Eaton–Kortum economy: a continuum of goods with CES preferences of elasticity $\sigma_s$ within the sector, constant returns, productivities Fréchet with shape $\theta_s > \sigma_s - 1$ and level $T_{is} > 0$ in country $i$, and iceberg costs $\tau_{ijs} \ge 1$ from $i$ to $j$ with $\tau_{iis} = 1$; preferences across sectors are Cobb–Douglas with shares $\beta_{is}$, $\sum_s \beta_{is} = 1$. With $w_{is}$ the wage per efficiency unit in sector $s$ of country $i$, the sectoral trade shares and price indices are

$$\lambda_{ijs} = \frac{T_{is} (\tau_{ijs} w_{is})^{-\theta_s}}{\sum_l T_{ls} (\tau_{ljs} w_{ls})^{-\theta_s}}, \qquad P_{js} = \zeta_s \Bigl(\sum_i T_{is} (\tau_{ijs} w_{is})^{-\theta_s}\Bigr)^{-1/\theta_s},$$

with

$$\zeta_s = \Gamma\bigl(1 - (\sigma_s - 1)/\theta_s\bigr)^{1/(1-\sigma_s)},$$

and $P_i = \prod_s P_{is}^{\beta_{is}}$.

Country $i$ has groups $g \in G_i$ of $L_{ig} > 0$ workers each. A worker of group $ig$ has efficiency units $z = (z_1, \dots, z_S)$ with independent Fréchet marginals of shape $\kappa_{ig} > 1$ and scales $A_{igs} > 0$, $\Pr[z_s \le x] = e^{-A_{igs} x^{-\kappa_{ig}}}$, and works in a sector $s$ with $w_{is} z_s \ge w_{ik} z_k$ for all $k$. Efficiency units of different workers are perfect substitutes. Group income is $Y_{ig} = \sum_s w_{is} Z_{igs}$, where $Z_{igs}$ is the total of efficiency units supplied by group $ig$ to sector $s$; $Y_i = \sum_{g} Y_{ig}$; expenditure is $X_j = Y_j + D_j$ with transfers $\sum_j D_j = 0$; and an equilibrium is a wage matrix $w = (w_{is})$ with

$$\frac{1}{w_{is}} \sum_j \lambda_{ijs} \beta_{js} X_j = \sum_{g \in G_i} Z_{igs}$$

for all $i, s$. The welfare of group $ig$ is its ex ante real income $W_{ig} = Y_{ig}/(L_{ig} P_i)$.

## Remarks

The source's equation (2), Section 2, as printed in its working-paper versions (NBER Working Paper 23737, 2017, with $\gamma_s$ for $\zeta_s$; October 2020):

$$P_{js} = \zeta_s^{-1} \Bigl(\sum_i T_{is} (\tau_{ijs} w_{is})^{-\theta_s}\Bigr)^{-1/\theta_s}, \qquad \zeta_s \equiv \Gamma\Bigl(1 - \frac{\sigma_s - 1}{\theta_s}\Bigr)^{1/(1-\sigma_s)}.$$

## Depends on

No page: the statement is self-contained.

## Proof depends on

No page: a definition has no proof.

## Sources

- S. Galle, A. Rodríguez-Clare and M. Yi, "Slicing the pie: quantifying the aggregate and distributional effects of trade", *Review of Economic Studies* 90(1):331–375, 2023, <https://doi.org/10.1093/restud/rdac020>: Section 2, the model, trade shares (1), price indices (2), the Roy labor supply and market clearing (3)–(6), and the welfare measure of Section 2.3. (Read in the published version.)
