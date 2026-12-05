# Empirical yield response to water deficit

The FAO yield-response model predicts seasonal yield from a relative crop-evapotranspiration deficit and a selected response factor. It is an additional empirical assumption, not a consequence of water conservation.

Fix one crop, field area $A>0$, and complete growing season $[t_0,t_1]$ with $t_0<t_1$. Hold non-water growing conditions at their reference level. Let $E_c>0$ be [standard-condition crop ET](standard-crop-evapotranspiration.md) integrated over that season and area, and $0\le E_a\le E_c$ be actual crop ET over the same season and area, both in mm. Let $Y_m>0$ be maximum seasonal yield with water not limiting, and let $K_y>0$ be a selected dimensionless seasonal response factor. Assume

$$
K_y\left(1-\frac{E_a}{E_c}\right)\le1.
$$

Define the **predicted seasonal yield** by

$$
Y_a(Y_m,K_y,E_a,E_c)
=Y_m\left[1-K_y\left(1-\frac{E_a}{E_c}\right)\right].
$$

The predicted $Y_a$ has the same harvested-mass-per-area units as $Y_m$. This is the nonnegative-prediction domain of FAO-56 (1998), Chapter 8, “Yield-moisture stress relationship”, equation (90).

## Meaning of the ET inputs

$E_c$ is not the reference-surface ET total. Actual ET can be observed or estimated; the [dual-coefficient stress model](dual-coefficient-adjusted-evapotranspiration.md) is one possible estimator, not a required assumption of this response function. FAO writes equation (90) using $ET_{c,\mathrm{adj}}/ET_c$; the ratio of totals here equals the ratio of matching equal-period averages.

## Interpretation and limits

The equivalent relative-loss form is

$$
1-\frac{Y_a}{Y_m}=K_y\left(1-\frac{E_a}{E_c}\right).
$$

At $E_a=E_c$ the prediction is $Y_m$. Outside the stated nonnegative-prediction domain the linear expression is not a physical yield prediction; truncating it at zero would define a different model.

$K_y$ is an input to the response model, not an output of the water balance. FAO describes it as crop specific and potentially varying over the growing season. Table 24 is headed “Seasonal yield response functions”; the text notes different effects of deficits during vegetative growth, flowering, yield formation and ripening. Selecting a factor requires crop/period evidence and does not establish accuracy for a particular field.

This page uses a full-season coefficient and full-season ET amounts. FAO also discusses growth-period factors, but their effects on seasonal harvest require a separate model. Neither applying a seasonal factor to one week's ET ratio nor calling a growth stage's response “harvest during that stage” follows from equation (90). Nutrient limitation, disease, salinity or changed management can invalidate this water-stress-only interpretation.

## Why a budget cannot select the yield

For the same $Y_m>0$ and ratio $r=E_a/E_c<1$, two distinct admissible factors predict relative yields differing by

$$
\frac{Y_{a,1}}{Y_m}-\frac{Y_{a,2}}{Y_m}
=(K_{y,2}-K_{y,1})(1-r)\ne0.
$$

This substitution demonstrates dependence on the response factor. Neither choice changes the water ledger; it does not select the factor supported by observations or predict yield from one week. The [weekly capstone](weekly-water-budget-capstone.md) gives a numerical comparison using one identical full-season water account.

Parameter estimation, stage-resolved response identification and spatially coupled soil-water/yield models are graduate continuations.

## Depends on

- [Standard-crop evapotranspiration](standard-crop-evapotranspiration.md)

## Proof depends on

None.

## Sources

- Allen, R. G., Pereira, L. S., Raes, D. and Smith, M. (1998), [*Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56, Chapter 8](https://www.fao.org/4/x0490e/x0490e0e.htm): “Yield-moisture stress relationship”, equation (90), printed p. 176, and Table 24, “Seasonal yield response functions”. The chapter attributes the relationship and crop/period factors to FAO Irrigation and Drainage Paper 33. The source's discussion, not the daily units printed beside the rates, determines the response period.
