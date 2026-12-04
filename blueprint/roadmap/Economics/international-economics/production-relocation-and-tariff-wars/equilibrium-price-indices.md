# Equilibrium price indices in Ossa's two-country model

In [Ossa's two-country model](ossa-two-country-model.md), for all admissible tariffs,

$$G_1 = \Bigl[\frac{qp^{\sigma}}{\mu L_1}\,\frac{1 - (\theta\tau_{12})^{1-\sigma}}{1 - (\theta\tau_{21}\theta\tau_{12})^{1-\sigma}}\Bigr]^{1/(\sigma-1)}, \qquad G_2 = \Bigl[\frac{qp^{\sigma}}{\mu L_2}\,\frac{1 - (\theta\tau_{21})^{1-\sigma}}{1 - (\theta\tau_{21}\theta\tau_{12})^{1-\sigma}}\Bigr]^{1/(\sigma-1)}.$$

In particular each country's price index is strictly decreasing in its own tariff, whatever the other country's tariff: $\partial G_1/\partial t_{21} < 0$ and $\partial G_2/\partial t_{12} < 0$.

**Proof.** Put $x_j = G_j^{\sigma-1}\mu L_j$. The market-clearing conditions read $qp^{\sigma} = x_1 + (\theta\tau_{12})^{1-\sigma}x_2$ and $qp^{\sigma} = (\theta\tau_{21})^{1-\sigma}x_1 + x_2$, a linear system whose determinant $1 - (\theta\tau_{21}\theta\tau_{12})^{1-\sigma}$ is positive since $\theta\tau_{ij} > 1$ and $\sigma > 1$; solving it gives the formulas. In the formula for $G_1$, $\tau_{21}$ appears only in the denominator, which increases with $\tau_{21}$, so $G_1$ strictly decreases in $t_{21}$; symmetrically for $G_2$ and $t_{12}$.

## Depends on

- [Ossa's two-country model of tariffs with production relocation](ossa-two-country-model.md)

## Proof depends on

No page: the proof solves a two-by-two linear system and reads off monotonicity, as shown above.

## Sources

- R. Ossa, "A “new trade” theory of GATT/WTO negotiations", *Journal of Political Economy* 119(1):122–152, 2011, <https://doi.org/10.1086/659371>: Section II.A.2, equations (6)–(7), and Section II.A.3 (each price index is monotonically decreasing in the own tariff). (Read in the published version.)
