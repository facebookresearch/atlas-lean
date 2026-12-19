# Anderson-van Wincoop structural gravity with multilateral resistance

In the CES Armington model with market clearing, bilateral trade satisfies structural gravity with elasticity $\sigma-1$, the inward resistance is the CES price index, and with symmetric trade costs and balanced trade the two resistance terms can be taken equal.

**Setting.** Each of $N\ge 2$ countries produces a distinct good (Armington) with output value $Y_i>0$; country $j$ spends $E_j>0$, and $Y=\sum_iY_i=\sum_jE_j$. Preferences are CES across origins with elasticity $\sigma>1$ and weights $\beta_i>0$ common to all importers. Trade costs $t_{ij}\ge1$ are iceberg costs from $i$ to $j$, with $t_{ii}=1$ and $t_{ik}t_{kj}\ge t_{ij}$, as in the structural gravity definition. The delivered price is $p_it_{ij}$ with $p_i>0$ the origin price. Then

$$
X_{ij}=\left(\frac{\beta_ip_it_{ij}}{P_j}\right)^{1-\sigma}E_j,\qquad P_j=\Big(\sum_{i=1}^N(\beta_ip_it_{ij})^{1-\sigma}\Big)^{1/(1-\sigma)},
$$

and market clearing requires $\sum_jX_{ij}=Y_i$ for all $i$.

**Theorem (Anderson & van Wincoop 2003).** In equilibrium the flows form a [structural gravity system](structural-gravity-system.md) with $\varepsilon=\sigma-1$:

$$
X_{ij}=\frac{Y_iE_j}{Y}\left(\frac{t_{ij}}{\Pi_iP_j}\right)^{1-\sigma},\qquad \Pi_i^{1-\sigma}=\sum_{j=1}^N\left(\frac{t_{ij}}{P_j}\right)^{1-\sigma}\frac{E_j}{Y},
$$

where $P_j$ is the CES price index and satisfies $P_j^{1-\sigma}=\sum_i(t_{ij}/\Pi_i)^{1-\sigma}Y_i/Y$. If moreover $t_{ij}=t_{ji}$ and $E_i=Y_i$ for all $i,j$, the resistance equations have a solution with $\Pi_i=P_i$ for all $i$, determined by

$$
P_j^{1-\sigma}=\sum_{i=1}^NP_i^{\sigma-1}\,t_{ij}^{1-\sigma}\,\frac{Y_i}{Y}.
$$

**Proof idea.** Market clearing gives $(\beta_ip_i)^{1-\sigma}=Y_i/(Y\,\Pi_i^{1-\sigma})$; substituting into the demand and price-index equations yields the system. Under symmetry and balanced trade the two resistance equations coincide when $\Pi=P$.

## Depends on

- [Structural gravity system of bilateral trade flows](structural-gravity-system.md)

## Proof depends on

None.

## Sources

- [Anderson & van Wincoop (2003), Gravity with gravitas: a solution to the border puzzle, American Economic Review](https://doi.org/10.1257/000282803321455214)
