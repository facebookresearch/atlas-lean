# Root-zone water stress coefficient

The FAO soil-water-stress model assigns no transpiration reduction until readily available water is depleted, then a linear reduction. Its dimensionless coefficient is an assumed response to depletion, not a consequence of conservation.

Fix one root zone over a fixed field area, with its total available water $\mathrm{TAW}$ and depletion fraction $p$, and let $D_r$ be the root-zone water depletion measured against the same field-capacity reference. Assume

- $\mathrm{TAW} > 0$, in mm (water depth over the fixed area),
- $0 \le p < 1$, dimensionless,
- $0 \le D_r \le \mathrm{TAW}$, in mm.

On exactly this domain, the root-zone water stress coefficient is the dimensionless quantity

$$
K_s(D_r, \mathrm{TAW}, p) =
\begin{cases}
1, & 0 \le D_r \le p\,\mathrm{TAW},\\[4pt]
\dfrac{\mathrm{TAW} - D_r}{(1 - p)\,\mathrm{TAW}}, & p\,\mathrm{TAW} < D_r \le \mathrm{TAW}.
\end{cases}
$$

The threshold $p\,\mathrm{TAW}$ is the readily available water $\mathrm{RAW}$, so the second branch can be written as $(\mathrm{TAW} - D_r)/(\mathrm{TAW} - \mathrm{RAW})$. The denominator $(1 - p)\,\mathrm{TAW}$ is strictly positive because $p < 1$ and $\mathrm{TAW} > 0$. No value of $K_s$ is defined for $D_r < 0$, $D_r > \mathrm{TAW}$, $\mathrm{TAW} = 0$, or $p \ge 1$.

## Interpretation

- The two branches agree at the threshold: at $D_r = p\,\mathrm{TAW}$ the second formula would give $(1 - p)\,\mathrm{TAW} / ((1 - p)\,\mathrm{TAW}) = 1$, so $K_s$ is continuous on its domain.
- On the second branch $K_s$ decreases linearly in $D_r$ from 1 toward 0 and reaches $K_s = 0$ exactly at $D_r = \mathrm{TAW}$, the wilting-point state. Hence $0 \le K_s \le 1$ throughout the domain.
- When $p = 0$, the first branch covers only $D_r = 0$, and stress begins as soon as any water is depleted.
- The case $\mathrm{TAW} = 0$, allowed by the total available water definition, is excluded here because both the threshold and the denominator degenerate.

## Caveats

- The domain $0 \le D_r \le \mathrm{TAW}$ is a restriction of this definition, not a property of depletion in general: depletion as a signed storage difference can fall outside it, for example after a wetting event above field capacity. Any daily budget that feeds $D_r$ into $K_s$ must first establish that $D_r$ lies in the domain.
- FAO-56 uses $K_s$ as a multiplier on crop transpiration in its adjusted crop evapotranspiration procedures. That use, and how $D_r$ is updated from day to day, belong to other pages.

## Depends on

- [Root-zone water depletion](root-zone-water-depletion.md)
- [Readily available root-zone water](readily-available-root-zone-water.md)
- [Total available root-zone water](total-available-root-zone-water.md)

## Proof depends on

None.

## Sources

- Allen, R. G., Pereira, L. S., Raes, D., and Smith, M. (1998). [Crop Evapotranspiration: Guidelines for Computing Crop Water Requirements, FAO Irrigation and Drainage Paper 56, Chapter 8, eq. 84](https://www.fao.org/4/x0490e/x0490e0e.htm). Food and Agriculture Organization of the United Nations, Rome.
