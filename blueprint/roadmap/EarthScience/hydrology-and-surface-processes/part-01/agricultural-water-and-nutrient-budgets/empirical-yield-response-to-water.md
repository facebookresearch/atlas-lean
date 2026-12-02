# Empirical yield response to water deficit

The FAO yield-response model relates relative yield loss to relative crop-evapotranspiration deficit through a crop- and period-dependent factor. It is an additional empirical response assumption, not a consequence of a conserved water budget.

## Seasonal quantities and domain

Fix one crop, a field area $A>0$ and a complete growing season $[t_0,t_1]$ with $t_0<t_1$. Hold non-water growing conditions at their reference level in this water-stress-only use. Define:

- $E_c>0$: the total standard-condition crop evapotranspiration for this season, in mm.
- $E_a$: actual crop evapotranspiration over the same area and season, in mm, with $0\le E_a\le E_c$.
- $Y_m>0$: the reference maximum seasonal yield with water not limiting; $Y_a$ is the predicted actual seasonal yield, in the same harvested-mass-per-area units as $Y_m$.
- $K_y>0$: a selected dimensionless seasonal yield-response factor.

The [ET definitions](reference-and-actual-evapotranspiration.md) distinguish standard-condition crop ET from reference $ET_o$. Integrating matching rates gives $E_a$ and $E_c$; $E_c$ is not the reference-surface ET total. FAO equation (90) writes the ratio as $ET_{c,\mathrm{adj}}/ET_c$; using totals here means equal-period averages multiplied by the same season length.

## Conditional response model

FAO-56 (1998), Chapter 8, “Yield-moisture stress relationship”, equation (90), specifies

$$
1-\frac{Y_a}{Y_m}=K_y\left(1-\frac{E_a}{E_c}\right).
$$

With $r=E_a/E_c\in[0,1]$, its explicit prediction is

$$
Y_a=Y_m\bigl[1-K_y(1-r)\bigr].
$$

For this prediction to represent a nonnegative yield, restrict its use further to $K_y(1-r)\le1$. At $r=1$ it gives $Y_a=Y_m$. Outside the nonnegative-prediction range, the linear formula is not a physical yield prediction; truncating it at zero would define a different response model.

## Interpretation and limits

$K_y$ is an input to the response model, not an output of the water balance. FAO describes it as crop specific and potentially varying over the growing season. Table 24 is headed “Seasonal yield response functions”; the accompanying text notes different effects of deficits during vegetative growth, flowering, yield formation and ripening. Selecting a response factor requires evidence about the crop and period and does not establish accuracy for a particular field.

This page deliberately uses a full-season coefficient and full-season ET amounts. FAO also discusses growth-period factors, but interpreting their effects on seasonal harvest is a separate model. Neither applying a seasonal factor to a single week's ET ratio nor calling a growth stage's response “harvest during that stage” follows from equation (90). Nutrient limitation, disease, salinity or changing management can invalidate the simplified water-stress-only interpretation.

## Why a budget cannot select the yield

For the same $Y_m>0$ and $0\le r<1$, two admissible candidate response factors $K_{y,1}\ne K_{y,2}$ predict relative yields differing by

$$
\frac{Y_{a,1}}{Y_m}-\frac{Y_{a,2}}{Y_m}
=(K_{y,2}-K_{y,1})(1-r)\ne0.
$$

This elementary substitution demonstrates dependence on the chosen response factor. Neither choice changes the water ledger. It does not show which response factor is supported by observations, and it does not predict yield from one week.

Crop-response parameter estimation, stage-resolved response identification and spatially coupled soil-water/yield models are graduate continuations.

## Depends on

- [Reference, standard-crop and water-stress-adjusted evapotranspiration](reference-and-actual-evapotranspiration.md)

## Proof depends on

- [Reference, standard-crop and water-stress-adjusted evapotranspiration](reference-and-actual-evapotranspiration.md)

## Sources

- Allen, R. G., Pereira, L. S., Raes, D. and Smith, M. (1998), [*Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56, Chapter 8](https://www.fao.org/4/x0490e/x0490e0e.htm): “Yield-moisture stress relationship”, equation (90), printed p. 176, and Table 24, “Seasonal yield response functions”. The chapter attributes the relationship and crop/period factors to FAO Irrigation and Drainage Paper 33. The source's discussion, not the daily units printed beside the rates, determines the response period.
