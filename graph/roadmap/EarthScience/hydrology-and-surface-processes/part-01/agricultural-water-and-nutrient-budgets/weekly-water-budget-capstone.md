# What follows from a week's water budget?

A worked field-accounting exercise: a closed weekly water ledger fixes final storage, but does not fix every intermediate storage or crop yield. The stock-flow and nutrient-budget identities supply its accounting principles.

Start from the [undergraduate course guide](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/agricultural-environmental-systems-undergraduate.md) and the [agricultural reading route](README.md). This page is exposition: the numerical data are stipulated teaching inputs, not field observations or fitted crop parameters.

## Boundary and one-week ledger

Fix a horizontal area of **1 m²** and a root-zone depth that does not change during the week. Storage $S$ is **total water** in that root zone, expressed as an equivalent depth in millimetres over the same area. Thus 1 mm is 1 litre over this unit area. It is not volumetric moisture content or depletion; use the [storage definitions](root-zone-water-content-and-storage.md) to translate those quantities.

Stocks are measured at the start and end of the week; every flux below is its **total over this same week**, in mm, not a rate in mm/day. Rainfall is the gross input onto the field patch; runoff is its separately recorded surface loss. Irrigation is net infiltrated water, so conveyance/application losses are outside this ledger. Actual evapotranspiration is the water loss attributed to the root zone, not reference ETo. We assume no capillary rise, lateral subsurface exchange, changing root boundary or other unlisted source/sink; canopy interception and changes in plant/interception storage are neglected. Capacity is adequate, so there is no omitted overflow term.

| Quantity | mm | Sign in storage change |
|---|---:|---|
| Starting storage $S_0$ | 60 | Initial stock, not a flux |
| Rainfall $P$ | 18 | + |
| Irrigation $I$ | 7 | + |
| Actual evapotranspiration $ET_a$ | 12 | − |
| Runoff $RO$ | 3 | − |
| Drainage below the root zone $DR$ | 4 | − |

The stipulated ledger is

$$
S_1-S_0=P+I-ET_a-RO-DR=18+7-12-3-4=6\ \mathrm{mm}.
$$

Therefore

$$
\boxed{S_1=60+6=66\ \mathrm{mm}.}
$$

Check the account without signed arithmetic: starting stock plus additions is $60+18+7=85$ mm; final stock plus removals is $66+12+3+4=85$ mm. The residual is zero. That checks arithmetic under the assumed boundary; it does not prove that every measurement is accurate or that a missing pair of equal-and-opposite fluxes was absent.

## Translating FAO's depletion convention

FAO-56 (1998), Chapter 8, **“Soil water balance”**, equation (85), uses daily **depletion** $D_r$, not storage. In its notation,

$$
D_{r,i}=D_{r,i-1}-(P-RO)_i-I_i-CR_i+ET_{c,i}+DP_i.
$$

Its irrigation is net infiltrated depth; $CR$ is capillary rise and $DP$ is deep percolation. The ET term is the crop water loss, using the stress adjustment where appropriate; it must not be replaced unconditionally by reference ETo or unstressed ETc. The [dual-coefficient ET model](dual-coefficient-adjusted-evapotranspiration.md), [standard-crop ET](standard-crop-evapotranspiration.md) and [reference ET](reference-evapotranspiration.md) pages distinguish these roles.

For fixed field-capacity reference storage $S_{fc}$ and fixed root-zone depth, use [root-zone depletion](root-zone-water-depletion.md), $D_{r,i}=S_{fc}-S_i$. Cancelling $S_{fc}$ changes the signs: rainfall and irrigation increase storage but decrease depletion. With $CR=0$, $DP=DR$ and the actual ET loss denoted $ET_a$, summing those daily balances gives the weekly ledger above. Weekly depletion falls by 6 mm; its absolute value is unknown until $S_{fc}$ is specified. If the root-zone boundary or reference changes, this cancellation alone is not the balance for the new volume.

The supplied drainage of 4 mm is **not calculated from FAO equation (88)**. That equation is a daily drainage closure following wetting, under FAO's field-capacity convention. A weekly budget without daily wetting/storage information cannot validate that closure. Likewise, the [capped-loss ODE](field-water-budget-with-capped-losses.md) is a different mathematical closure, not FAO's coefficient model.

## Many periods: cancel the intermediate stocks

For $n\ge0$ consecutive periods with the same fixed boundary and consistent units, write

$$
S_{k+1}-S_k=P_k+I_k-ET_{a,k}-RO_k-DR_k,\qquad 0\le k<n.
$$

Add the equations. For example, when $n=3$ the stock side is

$$
(S_1-S_0)+(S_2-S_1)+(S_3-S_2)=S_3-S_0.
$$

Each intermediate $S_j$ appears once with each sign. Hence

$$
S_n=S_0+\sum_{k=0}^{n-1}(P_k+I_k)
-\sum_{k=0}^{n-1}(ET_{a,k}+RO_k+DR_k).
$$

For $n=0$ both sums are empty and the identity is $S_0=S_0$. This is the [canonical stock-flow identity](../../../../Economics/national-accounts-money-and-prices/stock-flow-identity/stock-eq-initial-add-flows.md), specialized to water, with other stock changes zero. Aggregating daily data to a week requires **summing amounts**, or integrating rates; inserting a daily rate directly into this equation changes its units.

## Conservation is not a feasibility certificate

Let $C\ge0$ be a fixed permitted upper storage, in mm, and let $B_j$ denote the cumulative expression on the right of the multi-period balance through period $j$. Because $S_j=B_j$, nonnegative and bounded storage at **every recorded boundary** requires and is equivalent to

$$
0\le B_j\le C\qquad\text{for every }0\le j\le n.
$$

Conservation supplies the expression for $B_j$, not these inequalities. The lower condition is the same prefix-accounting idea as the [nutrient budget with harvest export](nutrient-budget-with-harvest-export.md). For this one-week endpoint, $S_1=66$ is nonnegative and requires $C\ge66$; this says nothing about an unobserved within-week peak or dip. “Adequate capacity” is an assumption of the exercise, not a deduction from its endpoint.

A counterexample to endpoint reasoning uses $S_0=1$ mm, first-period removal 2 mm with no input, then second-period input 2 mm with no removal. The ledger gives $S_1=-1$ and $S_2=1$. It conserves algebraically, but the first-period trajectory is physically infeasible. Taking $\max(0,S_j)$ afterwards would change the balance unless the unmet withdrawal were also changed.

The [capped-loss model](field-water-budget-with-capped-losses.md) instead modifies the loss laws so they vanish at zero; its stated nonnegativity result does **not** impose a field-capacity upper bound. The [robust irrigation model](robust-feasibility-of-an-irrigation-plan.md) adds interval, action-cap and feedback assumptions to keep storage in a chosen safe range. Neither validates a forecast, estimates coefficients, or follows from conservation alone. Field capacity is a drainage/availability reference, not generally the physical saturation capacity.

## Same water budget, different yields

Yield is not a term in the water ledger. The six supplied numbers do not specify crop type, phenological stage, nutrient availability, potential yield, standard-condition seasonal ET or a yield-response coefficient.

FAO-56's **“Yield-moisture stress relationship”**, equation (90), is an additional response model. To illustrate its logical independence from accounting, extend the week to the **same hypothetical full growing season in both models**, with actual ET total $E_a=300$ mm (including this week's 12 mm), standard-condition crop ET total $E_c=400$ mm, and maximum yield $Y_m=8$ t/ha. These are extra stipulated inputs, not inferred from the weekly ledger. All other water stocks and fluxes in the seasonal extension are identical between the models.

For a hypothetical seasonal parameter $K_y$, apply

$$
Y_a=Y_m\left[1-K_y\left(1-\frac{E_a}{E_c}\right)\right].
$$

Here $E_c>0$ and $Y_m>0$, with matching crop/field/time definitions. In this example $E_a/E_c=3/4$:

- **Model A:** $K_y=1$ predicts $Y_a=8(1-1/4)=6.0$ t/ha.
- **Model B:** $K_y=1.2$ predicts $Y_a=8(1-1.2/4)=5.6$ t/ha.

Both predictions are nonnegative, and both leave the exact weekly water account and its 66 mm endpoint untouched. Neither parameter is asserted to fit a real crop or field. Choosing between them requires response evidence, not better cancellation of water stocks. Nutrient stress or stage-specific damage could require different models again.

The [empirical response page](empirical-yield-response-to-water.md) states the model's domain and limitations. FAO's Table 24 contains **seasonal** response factors and the text distinguishes growth periods; applying a seasonal factor to each individual week is not justified. The actual daily ET stress coefficient $K_s$ is not the yield coefficient $K_y$. A conservation equation and an empirical response must never be conflated.

## Nutrient companion and graduate continuations

For a chosen field nutrient inventory, reuse $N_{k+1}=N_k+a_k-\ell_k-e_k$ from the [harvest-export budget](nutrient-budget-with-harvest-export.md), with all nutrient stocks and transfers in **kg of that nutrient per hectare**, not water millimetres. Exported harvest is a boundary loss. Uptake is internal only if both soil and crop nutrient stores are included in the chosen inventory. Drainage volume alone does not give nutrient loss without concentrations and a transport model; a water account alone does not determine harvested biomass.

Spatial soil-water transport needs flux laws and spatial boundary/initial conditions. Estimating crop-response parameters needs observations and an identification/uncertainty model. Those are graduate signposts, not hidden steps in obtaining 66 mm.

## Questions to submit

1. Show both the signed 66 mm calculation and the 85 mm input/output check. Which assumptions make them the same account?
2. Derive the $n$-period identity and explain the empty-period case. Link the canonical stock-flow result.
3. Give an intermediate-stock counterexample and state the prefix bounds that rule it out. What extra information is needed inside a week?
4. Explain why substituting ETo for the given 12 mm actual ET is not licensed.
5. Recompute both seasonal yield predictions and list every extra input that the weekly budget did not supply.
6. Choose a nutrient inventory and explain whether plant uptake and harvest are internal transfers or boundary fluxes for it.

## Sources

- Allen, R. G., Pereira, L. S., Raes, D. and Smith, M. (1998), [*Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56, Chapter 8](https://www.fao.org/4/x0490e/x0490e0e.htm): “Soil water balance”, equations (85)–(88); “Yield-moisture stress relationship”, equation (90), printed p. 176, and Table 24. The numerical water ledger and hypothetical seasonal response comparison are worked exercises using these conventions, not FAO field data.
- [Canonical stock-flow identity](../../../../Economics/national-accounts-money-and-prices/stock-flow-identity/stock-eq-initial-add-flows.md), for finite cancellation; [nutrient harvest-export budget](nutrient-budget-with-harvest-export.md), for the prefix-accounting criterion. See the course guide for curriculum-selection evidence and the separate formalization-status crosswalk.