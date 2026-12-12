# Structural gravity system of bilateral trade flows

Structural gravity expresses each bilateral trade flow as exporter output times importer expenditure, scaled by a bilateral trade-cost term deflated by outward and inward multilateral resistance indices that are jointly determined by market clearing.

**Setting.** There are locations $i,j\in\{1,\dots,N\}$ with $N\ge 2$, outputs $Y_i>0$, expenditures $E_j>0$ and world output $Y=\sum_i Y_i=\sum_j E_j$. Bilateral trade costs $t_{ij}\in[1,\infty)$ are indexed origin $i$ first, as the transpose of an [iceberg trade-cost matrix](iceberg-trade-cost-matrix.md). The trade elasticity is a constant $\varepsilon>0$.

**Definition (Structural gravity system).** Flows $X_{ij}\ge 0$ from $i$ to $j$ form a structural gravity system if there are positive numbers $\Pi_1,\dots,\Pi_N$ and $P_1,\dots,P_N$ with

$$
X_{ij}=\frac{Y_i\,E_j}{Y}\left(\frac{t_{ij}}{\Pi_i\,P_j}\right)^{-\varepsilon}\quad\text{for all}\ i,j,
$$

where the outward resistances $\Pi_i$ and inward resistances $P_j$ solve

$$
\Pi_i^{-\varepsilon}=\sum_{j=1}^N\left(\frac{t_{ij}}{P_j}\right)^{-\varepsilon}\frac{E_j}{Y},\qquad P_j^{-\varepsilon}=\sum_{i=1}^N\left(\frac{t_{ij}}{\Pi_i}\right)^{-\varepsilon}\frac{Y_i}{Y}.
$$

**Conventions.** The resistance equations are equivalent to the adding-up conditions $\sum_j X_{ij}=Y_i$ and $\sum_i X_{ij}=E_j$. The pair $(\Pi,P)$ is determined at most up to the rescaling $(\Pi_i,P_j)\mapsto(\lambda\Pi_i,P_j/\lambda)$ with $\lambda>0$, so a normalization is imposed. In the CES Armington model $\varepsilon=\sigma-1$ with $\sigma>1$ the elasticity of substitution.

## Depends on

- [Iceberg trade costs between locations](iceberg-trade-cost-matrix.md)

## Proof depends on

None.

## Sources

- [Anderson & van Wincoop (2003), Gravity with gravitas: a solution to the border puzzle, American Economic Review](https://doi.org/10.1257/000282803321455214)
