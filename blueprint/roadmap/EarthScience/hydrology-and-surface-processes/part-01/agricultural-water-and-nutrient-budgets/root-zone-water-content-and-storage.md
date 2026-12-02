# Root-zone water storage from volumetric content

For a fixed root zone, total water storage is the equivalent water depth obtained from its representative volumetric water content.

Fix a horizontal field area $A>0$ in m² and a root-zone depth $Z_r>0$ in metres. Let $\theta$ be water volume divided by bulk soil volume (m³/m³), assumed homogeneous or a representative volume average over this fixed root zone. For a fixed saturated content $0\le\theta_{sat}\le1$, restrict $0\le\theta\le\theta_{sat}$. Define the **total root-zone water storage**, in mm over the same area, by

$$
S(Z_r,\theta)=1000Z_r\theta.
$$

The upper boundary is the soil surface and the lower boundary is the fixed depth $Z_r$; there is no changing root boundary in this definition. The factor 1000 converts metres to millimetres, and the area cancels when water volume is divided by field area.

## Measurement and interpretation

One mm over 1 m² is one litre. The storage is a total water depth, not gravimetric moisture content, a flux rate, or just water above the wilting point. A point-sensor reading is not automatically the representative root-zone average. For a uniform 0.30 m root zone with $\theta=0.20$, storage is $1000(0.30)(0.20)=60$ mm.

Saturation means all pores are water-filled. Field capacity is a drainage reference and need not equal saturation. The same storage function can be evaluated at a specified field-capacity or wilting-point content; these reference states do not change what total storage measures.

## Storage is not depletion or available water

[Root-zone depletion](root-zone-water-depletion.md) is the signed shortfall from a fixed field-capacity storage. [Total available water](total-available-root-zone-water.md) is the difference between field-capacity and wilting-point storage, not the total water stock. [Readily available water](readily-available-root-zone-water.md) and the [water-stress coefficient](root-zone-water-stress-coefficient.md) add response-model assumptions.

The content-domain assumption bounds storage at the instant described. It does not prove that a time-evolution law preserves that domain. The [field water budget with capped losses](field-water-budget-with-capped-losses.md) supplies a different dynamical closure, not a transcription of FAO's coefficients. Spatial soil-water transport is a graduate continuation.

## Depends on

None.

## Proof depends on

None.

## Sources

- Brouwer, C., Goffeau, A. and Heibloem, M. (1985), *Irrigation Water Management: Training Manual No. 1, Introduction to Irrigation*, FAO, provisional edition, [Chapter 2, “Soil and water”](https://www.fao.org/4/R4082E/r4082e03.htm), §§2.3.1–2.3.4 and 2.4: equivalent-depth and volumetric moisture content, saturation, field capacity, wilting point and available water. The storage formula is the fixed-depth volume-to-area conversion illustrated in §2.3.1.
- Allen, R. G., Pereira, L. S., Raes, D. and Smith, M. (1998), [*Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56, Chapter 8](https://www.fao.org/4/x0490e/x0490e0e.htm): “Total available water (TAW)”, equation (82), and “Soil water balance”, equation (87), for the root-zone depth/content convention and its depletion interpretation.
