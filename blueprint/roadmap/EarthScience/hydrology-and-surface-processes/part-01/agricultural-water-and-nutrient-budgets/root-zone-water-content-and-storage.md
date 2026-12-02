# Root-zone water content, storage and FAO depletion

For a fixed root zone, volumetric water content determines total water storage as an equivalent depth. FAO-56 instead tracks depletion from field capacity and defines available-water thresholds and a soil-water stress coefficient.

## Fixed boundary and soil-water state

Fix a field area $A>0$ in m² and a root-zone depth $Z_r>0$ in metres, from the soil surface to one fixed lower boundary. The volumetric water content $\theta$ is water volume divided by bulk soil volume (m³/m³). Assume a homogeneous profile, or that $\theta$ is a representative volume average over this fixed root zone. A point-sensor value is not automatically that average. All quantities below refer to the same instant and boundary; root growth and spatial transport are outside this lumped description.

Let the wilting-point, field-capacity and saturated contents satisfy

$$
0\le\theta_{wp}\le\theta_{fc}\le\theta_{sat}\le1,
\qquad 0\le\theta\le\theta_{sat}.
$$

Define total storage and its reference values, in mm of water over the field area, by

$$
S=1000Z_r\theta,\qquad
S_{wp}=1000Z_r\theta_{wp},\qquad
S_{fc}=1000Z_r\theta_{fc},\qquad
S_{sat}=1000Z_r\theta_{sat}.
$$

The factor 1000 converts metres to millimetres. One mm over 1 m² is one litre. These are total water depths, not gravimetric moisture content and not water flux rates.

## Depletion and available water

With a fixed field-capacity reference, define depletion by

$$
D_r=S_{fc}-S=1000Z_r(\theta_{fc}-\theta).
$$

For the previous day's root-zone water content, this is FAO-56 Chapter 8, “Soil water balance”, equation (87). Added water increases $S$ and decreases $D_r$. A negative value of this signed difference describes water above field capacity; it is not a negative water stock.

FAO's **total available water**, equation (82), and **readily available water**, equation (83), are

$$
\mathrm{TAW}=1000(\theta_{fc}-\theta_{wp})Z_r=S_{fc}-S_{wp},
\qquad \mathrm{RAW}=p\,\mathrm{TAW},
$$

where $0\le p<1$ is the selected depletion fraction. Thus $S-S_{wp}=\mathrm{TAW}-D_r$ is the signed surplus above wilting-point storage. In the availability range $\theta_{wp}\le\theta\le\theta_{fc}$ it is nonnegative plant-available water. Below wilting point, its negative value is a deficit relative to that reference, not a negative physical quantity of available water. Total storage $S$ still includes water held below the wilting-point reference.

## Soil-water stress coefficient

For the FAO stress model, additionally assume $\theta_{fc}>\theta_{wp}$ and restrict the depletion to $0\le D_r\le\mathrm{TAW}$. Then $(1-p)\mathrm{TAW}>0$. Equation (84), in “Water stress coefficient”, defines

$$
K_s=
\begin{cases}
1,&0\le D_r\le\mathrm{RAW},\\[3pt]
\dfrac{\mathrm{TAW}-D_r}{(1-p)\mathrm{TAW}},&\mathrm{RAW}<D_r\le\mathrm{TAW}.
\end{cases}
$$

The branches meet at $D_r=\mathrm{RAW}$, where the fraction equals 1. On this domain $0\le K_s\le1$, with zero at $D_r=\mathrm{TAW}$. This page defines no stress coefficient for zero TAW, $p=1$, depletion below zero, or depletion above TAW. Those cases cannot be handled by silently dividing by zero or extrapolating a negative stress coefficient.

The depletion fraction and the linear stress response are model choices, not consequences of conservation. FAO Table 22 gives typical depletion fractions for crop ET around 5 mm/day and discusses adjustments; selecting an appropriate value is separate from defining the coefficient.

## What these bounds do not say

The content-domain assumption implies $0\le S\le S_{sat}$ at the instant being described. It does not prove that a time-evolution law preserves that domain. FAO's daily model constrains $0\le D_r\le\mathrm{TAW}$ in equation (86), corresponding here to $S_{wp}\le S\le S_{fc}$, and assumes excess above field capacity drains within the day. Field capacity is not generally saturation capacity.

The [field water budget with capped losses](field-water-budget-with-capped-losses.md) is a different dynamical closure. It is not a transcription of FAO's coefficients, and is not a prerequisite for these definitions. Spatial soil-water transport and estimation of response parameters are graduate continuations.

## Depends on

None.

## Proof depends on

None.

## Sources

- FAO, [“Soil and water”](https://www.fao.org/4/R4082E/r4082e03.htm), §§2.3.1–2.3.4 and 2.4: equivalent-depth and volumetric moisture content, saturation (all pores filled), field capacity, wilting point and available water. The ordered contents above are the model's fixed-soil domain assumptions; multiplying by $1000Z_r$ gives their storage equivalents.
- Allen, R. G., Pereira, L. S., Raes, D. and Smith, M. (1998), [*Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56, Chapter 8](https://www.fao.org/4/x0490e/x0490e0e.htm): “Total available water (TAW)”, (82); “Readily available water (RAW)”, (83) and Table 22; “Water stress coefficient”, (84), printed p. 169; “Soil water balance”, (86)–(87). Storage is the equivalent-depth interpretation of the source's volumetric content; the storage/depletion translations above are elementary rearrangements under the fixed-boundary convention.
