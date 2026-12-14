# Root-zone water depletion

Irrigation scheduling asks how far the root zone sits below field capacity. Root-zone depletion measures that shortfall as an equivalent depth of water over the field, taken against a fixed root depth and a fixed field-capacity water content.

Fix a field of horizontal area $A>0$ and a root zone of depth $Z_r>0$ (m). Fix a saturated volumetric content $0\le\theta_{sat}\le1$, a field-capacity reference content $0\le\theta_{\mathrm{fc}}\le\theta_{sat}$, and a representative root-zone mean content $0\le\theta\le\theta_{sat}$, all in m³/m³. Let $S=1000Z_r\theta$ and $S_{\mathrm{fc}}=1000Z_r\theta_{\mathrm{fc}}$ be evaluations of the [root-zone storage function](root-zone-water-content-and-storage.md) at these two contents, both in mm. The **root-zone water depletion** is the real signed difference

$$
D_r = S_{\mathrm{fc}} - S = 1000\,Z_r\,(\theta_{\mathrm{fc}} - \theta),
$$

measured in mm of water depth over the fixed field area. The factor $1000$ converts metres of water to millimetres.

Assumptions: $Z_r$ and $\theta_{\mathrm{fc}}$ are held fixed. Two depletion values are compared only when they use the same root depth and the same field-capacity reference. $D_r$ is a signed difference. The definition allows $D_r < 0$, which occurs when storage exceeds field-capacity storage ($\theta > \theta_{\mathrm{fc}}$). It imposes no additional restriction to the field-capacity-to-wilting range.

## Interpretation

- $D_r > 0$ means the root zone holds less water than at field capacity. $D_r$ is then the depth of water, in mm, needed to bring it back to field capacity.
- $D_r = 0$ means the root zone is exactly at field-capacity storage.
- $D_r < 0$ means the root zone holds more water than at field capacity, for example right after heavy rain or irrigation and before free drainage has finished.
- At the same fixed reference, adding water raises storage and lowers depletion by the same depth.
- A depletion of $1$ mm over an area of $A$ $\mathrm{m^2}$ corresponds to $10^{-3}A$ $\mathrm{m^3}$, or $A$ litres, of water.

The second form of the display, $1000\,(\theta_{\mathrm{fc}} - \theta)\,Z_r$, is the expression FAO-56 uses (Chapter 8, eq. 87) to initialise depletion from a measured soil water content. Field capacity is the water a well-drained soil holds after free drainage has largely stopped. The soil-water sections of the FAO *Soil and water* manual describe this reference.

## Sign and domain caveat

The FAO-56 daily root-zone water balance in Chapter 8 keeps depletion between $0$ and the total available water $TAW$. Water above field capacity is treated as lost to deep percolation within the day. That bound is a restriction on the inputs of the later water-stress coefficient and of the daily balance. It is not part of this definition. Applying the stress calculation to a value with $D_r < 0$ or $D_r > TAW$ requires an explicit clipping or modelling choice.

## Depends on

- [Root-zone water storage from volumetric content](root-zone-water-content-and-storage.md)

## Proof depends on

None.

## Sources

- [Allen, Pereira, Raes and Smith, *Crop Evapotranspiration: Guidelines for Computing Crop Water Requirements*, FAO Irrigation and Drainage Paper 56, 1998, Chapter 8, eq. 87](https://www.fao.org/4/x0490e/x0490e0e.htm)
- Brouwer, C., Goffeau, A. and Heibloem, M. (1985), *Irrigation Water Management: Training Manual No. 1, Introduction to Irrigation*, FAO, provisional edition, [Chapter 2, “Soil and water”, §§2.3.1–2.3.4 and 2.4](https://www.fao.org/4/R4082E/r4082e03.htm).
