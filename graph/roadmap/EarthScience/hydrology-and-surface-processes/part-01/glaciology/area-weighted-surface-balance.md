# From stake observations to glacier-wide surface balance

**Theorem (surface balance by elevation band).** Fix one observation interval and a glacier footprint $G$. Partition $G$ into a nonempty finite family of disjoint measurable bands $G_i$ with finite positive areas $A_i$ and total area $A$. Let $b$ be the integrable signed surface balance in m w.e. over that interval, and $b_i$ its area mean on $G_i$. Then the glacier-wide specific surface balance is

$$
B_{\rm sfc}=\frac{1}{A}\int_G b\,dA
=\frac{\sum_i A_i b_i}{\sum_i A_i}.
$$

Splitting a uniform band into two bands of positive area and keeping its balance on both leaves this mean unchanged.

## Why the area weights appear

By the definition of a band's area mean, its water-equivalent volume is $\int_{G_i} b\,dA=A_i b_i$. The integral of an integrable function over a finite disjoint union of measurable sets is the sum of its integrals over the sets. Applying this to the bands gives the glacier's water-equivalent volume $V_{\rm we}=\sum_i A_i b_i$. Finite additivity of area gives the denominator $A=\sum_i A_i$. Dividing total volume by total area proves the formula. A stake gives a point reading; substituting it for $b_i$ is a separate assumption about the area it represents.

The positive-area weights are the scalar case of the [finite weighted mean](../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md); there is no zero-denominator convention to choose for a nonempty glacier. When $A_i$ is in m², $V_{\rm we}$ is in m³ water equivalent and $B_{\rm sfc}$ is in m w.e. The signed **surface mass contribution** is $\rho_w V_{\rm we}$ in kg. If a band's value is an estimate from one or more stakes, these are estimates too. The area formula does not turn a point observation into a band mean.

To check the formula, split a band of area $A_k$ and uniform balance $b_k$ into two positive areas $P,Q$ with $P+Q=A_k$. The replacements contribute $P b_k+Q b_k=A_k b_k$. Neither numerator nor denominator changes. Uniformity matters if both pieces are assigned the old value as a description of their actual balances; a nonuniform band needs the area means of its pieces.

## A published field check: Gulkana Glacier

Use the **measured winter snow balance** row in the [USGS Gulkana Glacier report, table 10, p. 19](https://pubs.usgs.gov/wri/wri034095/pdf/wrir.03-4095.pdf#page=29). For the April 1996 survey, sites A, B and D give 0.28, 0.43 and 1.17 m w.e. The report's 1993 mapped area fractions are 0.171, 0.202 and 0.627. Using the displayed inputs gives 0.86833 m w.e., or **0.87 m w.e.** to the table's precision. Equal site weights give only 0.63 m w.e. Repeating with the 1967 area fractions (0.193, 0.224, 0.583) gives **0.83 m w.e.** for the same three observations. Both weighted results reproduce the corresponding glacier-average columns. Their roughly 0.04 m w.e. difference comes solely from changing the area fractions in this calculation. It is not a newly measured change in snowfall. Reweighting these same point values does not by itself reconstruct the balance at the elevations of the [reference surface](glacier-hypsometry.md).

This is one winter snow component, not the report's annual balance. Its [“Area-Averaged Balances,” p. 18, equations (6)–(7)](https://pubs.usgs.gov/wri/wri034095/pdf/wrir.03-4095.pdf#page=28) explains the index-region weights and identifies a separate internal-ablation correction in the full budget. Do not add that correction to the measured snow row.

## Field exercise: the sign of the answer

These are illustrative readings on the same two end-of-summer visits one year apart. The mapped area and elevations are fixed for this exercise. All stakes are upright and anchored, with no uncorrected settling or superimposed ice. At the lower stake both surfaces are bare ice. At the upper stakes the first surface was bare of seasonal snow; a pit identifies it beneath the surviving snow on the second visit. Read $d_0$ and $d_1$ down from the stake top. “Retained snow” means this year's residual layer at the final reading; in the mass-balance convention it becomes firn as the next balance year begins.

| Stake and represented band | First exposed length (m) | Last exposed length (m) | Changed material and density (kg/m³) | Point balance (m w.e.) |
| --- | ---: | ---: | --- | ---: |
| L, lower band | 0.40 | 1.40 | Lost ice, 900 assumed | −0.90 |
| U1, upper band | 1.50 | 0.50 | Retained snow, 400 measured | +0.40 |
| U2, upper band | 1.70 | 0.50 | Retained snow, 500 measured | +0.60 |

**Convert each stake.** For L, the signed thickness is $0.40-1.40=-1.00$ m, giving $-1.00(900/1000)=-0.90$ m w.e. For U1 and U2 it is +1.00 and +1.20 m, respectively; converting with their own snow densities gives +0.40 and +0.60 m w.e. The numbers are changes over the interval, not depths of liquid standing on the glacier.

**Assign area.** The lower band covers 3 km² and L is taken to represent it. The upper band covers 1 km²; U1 and U2 are taken to represent equal halves of it. Its estimated balance is therefore +0.50 m w.e. Those are assumptions about spatial representation, not facts implied by the number of poles. With 4 km² of glacier, the calculation is

$$
B_{\rm sfc}=\frac{3(-0.90)+1(0.50)}{4}=-0.55\ \mathrm{m\ w.e.}
$$

The lower band contributes −2.70 million m³ w.e.; the upper contributes +0.50 million m³ w.e. The estimated surface exchange is therefore **−2.20 million m³ w.e., or −2.20 billion kg** for this interval. Splitting the model's uniform lower band into 1 and 2 km² gives lower-band contributions of −0.90 and −1.80 million m³ w.e.: the same total.

**Try weighting by instruments instead.** The unweighted mean of the *already density-corrected* stakes is $(-0.90+0.40+0.60)/3=+1/30$ m w.e. It reports a gain, although the area-weighted estimate is a loss. It has given the upper band two-thirds of the weight when the map gives it one-quarter. Equal stake weights would be justified in this representation model if every stake represented an equal area. Agreement can also occur by coincidence.

**What can you conclude?** Taken together, the glacier's bands lost mass through the snow and ice surface, even though the upper band gained. This does not measure total glacier mass change, meltwater runoff or change in terminus position. Use the [whole-glacier budget](glacier-mass-budget.md) to name what was not measured. If L were missing, +0.50 m w.e. would describe only the upper 1 km². Filling the lower 3 km² with zero would give +0.125 m w.e.; neither number is a supported glacier-wide estimate.

## Depends on

- [Measuring surface balance at a stake](stake-surface-balance.md)
- [Mapping the glacier into elevation bands](glacier-hypsometry.md)
- [Surface balance and total glacier mass change](glacier-mass-budget.md)
- [Volume of a depth over a catchment](../catchment-budgets-in-depth-and-volume-units/catchment-volume.md)

## Proof depends on

- [Finite weighted mean](../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)
- [Finite additivity of area as a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Measuring surface balance at a stake](stake-surface-balance.md)
- [Mapping the glacier into elevation bands](glacier-hypsometry.md)
- [Volume of a depth over a catchment](../catchment-budgets-in-depth-and-volume-units/catchment-volume.md)

## Sources

- [Integral over a finite disjoint union, `integral_iUnion_fintype`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L132-L137), for additivity of the signed integral in the numerator. Each band is measurable and the balance is integrable on it.

- Cogley et al., [*Glossary of Glacier Mass Balance and Related Terms* (2011), §§4.3–4.4.1, table 1, equations (4), (9)–(11)](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=17), and [“Glaciological method,” p. 47](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=57). We take **only the surface component**, a fixed footprint and the balance accumulated over one interval. The finite sum and subdivision identity are this area integral evaluated band by band.
- Cogley et al., [“Stake,” figure 13, pp. 86–87](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=96), and [“Water equivalent,” p. 96](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=106), for the signed observation and its units. The field sheet and counterexample specialize these formulas; they are not observations from the cited publications.
- O’Neel et al., [“Reanalysis of the US Geological Survey Benchmark Glaciers” (2019), §4.1 and figure 3; §4.5.2](https://doi.org/10.1017/jog.2019.66), for estimating a balance profile from distributed points, integrating over glacier hypsometry and testing sensitivity to the extrapolation method. The two-band assignment here is simpler than their fitted profiles.
