# Two bottles, two layers, one lake

Two bottles taken at equally spaced depths need not represent equal amounts of water. For dissolved oxygen, add the masses represented by the two layers before dividing by the lake's volume. This operation needs no assumption that the layers mix with each other.

## The inventory identity

At one instant, partition the lake water into two disjoint layers that cover it, with finite volumes $V_1,V_2>0$. For the same constituent on the same analytical basis, let $M_i$ be its mass in layer $i$, and $C_i=M_i/V_i$ its true volume-mean mass concentration. The whole-lake mass and volume are $M_1+M_2$ and $V_1+V_2$. Substituting $M_i=V_i C_i$ gives

$$
C_{\rm lake}=\frac{M_1+M_2}{V_1+V_2}=\frac{V_1 C_1+V_2 C_2}{V_1+V_2}.
$$

This is the ordinary [weighted mean](../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md), with water volumes as weights. The [average over a union](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Average.lean#L437 "MeasureTheory.average_union") gives the same identity for an integrable concentration field on measurable layers: the layers need not be internally uniform. Subtract the lake mean from the equal-weight mean and collect terms:

$$
\frac{C_1+C_2}{2}-C_{\rm lake}=\frac{(V_1-V_2)(C_2-C_1)}{2(V_1+V_2)}.
$$

Since the denominator is positive, the two means agree exactly when the volumes are equal **or** the concentrations are equal. Unequal volumes alone do not imply an error.

## Worked survey: evenly spaced, unequally weighted

Use this **illustrative** terraced lake, 4 m deep. Each depth band is 2 m thick, with the indicated constant horizontal area inside it. The two observations are at band midpoints, 1 and 3 m below the surface. For this example only, assume uniform oxygen within each band and exact readings. Since 1 mg/L is 1 g/m³, multiplying m³ by the displayed concentration gives grams.

| Band | Depth observed (m) | Area (m²) | Volume (m³) | Oxygen (mg/L) | Oxygen mass (g) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Upper, 0–2 m | 1 | 300 | 600 | 8 | 4800 |
| Lower, 2–4 m | 3 | 100 | 200 | 2 | 400 |

The inventory is 5200 g in 800 m³, hence **6.5 mg/L**. The two bottles average **5 mg/L**: the estimate is **1.5 mg/L too low** because the oxygen-rich layer contains three quarters of the water. If one location is selected at random within each band, the same two readings occur on every repetition under the stated uniformity assumption. In that design the expected equal-weight estimate is also 5 mg/L: its bias is −1.5 mg/L, not merely a discrepancy in one sample.

Remove the within-band assumption. Suppose instead that half the upper volume is at 4 mg/L, the sampled half still reads 8 mg/L, and the lower band is unchanged. The same fixed-depth bottles now accompany a true lake mean of 5 mg/L. Weighting the two point readings by volume still gives 6.5 mg/L, now 1.5 mg/L too high; the equally weighted 5 mg/L is right only by coincidence. Geometry gives the weights; it cannot make a point measurement representative.

## Check against Green Bay

Lesht's published Green Bay comparison reports model-calculated quantities, not two bottle readings. In the **two-layer ALDAR** column of Tables 2–3, the estimated upper-layer volume is 60.4 km³ and its total phosphorus mass is 672 Mg (metric tons). Dividing gives $672/(1000\times60.4)$ mg/L, or **0.0111 mg/L** to the reported precision. The factor 1000 follows from 1 Mg = 10⁹ mg and 1 km³ = 10¹² L. Do not mix one method's volume column with another method's mass estimate: the other program in Table 2 assigns 55.3 km³ to that same upper layer. Agreement with the published quotient checks units and arithmetic, not the basin geometry or spatial uniformity.

## Sources

- IUPAC, [*Gold Book*, 5th ed., “mass concentration”](https://goldbook.iupac.org/terms/view/M03713), also *Green Book*, 2nd ed., p. 42. Apply the definition to disjoint water volumes at the same instant; the difference formula above is its two-layer algebraic consequence.
- B. M. Lesht, [*Comparison of Two Computer Programs for Volume-Weighted Averaging of Limnological Data* (1988), §1, eq. (1); §2, “General Strategy”; §4, Tables 2–3, pp. 18–19](https://nepis.epa.gov/Exe/ZyPURL.cgi?Dockey=91013ZJ0.txt). Equation (1) defines the volume average; the tables supply the independent unit check.
