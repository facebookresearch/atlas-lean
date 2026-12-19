# Quantitative spatial equilibrium

A quantitative spatial equilibrium is an allocation of a mobile population across finitely many locations that differ in productivity, amenities and bilateral trade costs, with gravity trade clearing goods markets and free mobility equalising welfare.

**Setting.** There are locations $i=1,\dots,N$ with $N\ge 2$, total population $\bar L>0$, trade elasticity parameter $\sigma>1$, iceberg trade costs $\tau_{ij}\ge 1$ with $\tau_{ii}=1$, exogenous productivity $\bar A_i>0$ and amenity $\bar u_i>0$, and spillover elasticities $\alpha,\beta\in\mathbb R$. Each location produces a distinct good with labour; preferences over goods are CES with elasticity $\sigma$.

**Definition (quantitative spatial equilibrium).** A regular equilibrium is a population vector $L\in(0,\bar L]^N$ with $\sum_i L_i=\bar L$, wages $w_i>0$, and a common welfare level $W>0$ such that the following equations hold, with $A_i=\bar A_i L_i^{\alpha}$ and $u_i=\bar u_i L_i^{\beta}$ for every location. An extension to empty locations must separately specify their entry welfare and how their unavailable goods enter price indices and shipments.

$$
P_j^{1-\sigma}=\sum_{i=1}^{N}\Big(\frac{\tau_{ij}w_i}{A_i}\Big)^{1-\sigma},\qquad X_{ij}=\Big(\frac{\tau_{ij}w_i}{A_iP_j}\Big)^{1-\sigma}w_jL_j ,
$$

$$
w_iL_i=\sum_{j=1}^{N}X_{ij}\quad\text{(goods-market clearing)},\qquad W_i=\frac{u_iw_i}{P_i}\le W\ \text{with equality whenever}\ L_i>0 .
$$

The equilibrium is regular if $L_i>0$ for every $i$. Wages are determined up to a common scale, which is fixed by a normalisation such as $\sum_i w_iL_i=\bar L$.

**Conventions.** $X_{ij}$ is the value of goods shipped from $i$ to $j$; the sums in the price index run over locations with $L_i>0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Redding, S. J. and Rossi-Hansberg, E. (2017). Quantitative spatial economics. Annual Review of Economics 9, 21–58. [doi:10.1146/annurev-economics-063016-103713](https://doi.org/10.1146/annurev-economics-063016-103713)
- Allen, T. and Arkolakis, C. (2014). Trade and the topography of the spatial economy. Quarterly Journal of Economics 129(3), 1085–1140. [doi:10.1093/qje/qju016](https://doi.org/10.1093/qje/qju016)
