/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Surface excess and absolute adsorption

If `n` is the total amount introduced into a closed system, the homogeneous gas reference
contains `c_g * V_g`, and the surface excess is `σ = n - c_g * V_g`. When the Gibbs dividing
surface coincides with the adsorbing surface, the absolute uptake is `A = σ + c_g * V_a`,
or equivalently `n - c_g * (V_g - V_a)`. Physically `0 ≤ c_g`, `0 ≤ V_g` and `0 ≤ V_a`;
if the adsorption space lies inside the gas-accessible void then `V_a ≤ V_g`, with
`V_g = V₀ + V_a` and `V₀` the exterior gas volume. The formulas are total over the reals;
`σ` is a difference, not an amount constrained to be nonnegative.

The gap `A - σ = c_g * V_a` is nonnegative for `0 ≤ c_g, 0 ≤ V_a`, positive if both are
positive, and at most `ε` in absolute value if also `c_g * V_a ≤ ε`. It tends to zero
as either factor tends to zero with the other fixed. Shifting `V_g` by `d` changes `σ` by
`-c_g * d`; at fixed `n, c_g`, preserving `V_g - V_a` preserves `A`. For `0 < m`, dividing
`n, V_g, V_a` by the mass `m` scales both uptakes by `1 / m`.

If `A ≤ M`, `0 < V_a` and `M / V_a < c_g`, then `σ < 0`. This does not assert a universal
maximum: between two pressures the excess falls exactly when the reference correction grows
more than the absolute uptake. In particular, constant absolute uptake and strictly increasing
correction on a pressure interval imply strictly decreasing excess there.

Manometry and gravimetry measure excess. The reported near agreement for vapours below
0.1 MPa presumes a dividing surface close to the adsorbent and accurate void-volume or
buoyancy data. At higher pressures the conversion requires the adsorption-space and solid
volumes to be known experimentally; once the surfaces are aligned only `V_a` enters the
additive correction. Neither 0.1 MPa nor the 20–40 bar range reported for a hydrogen excess
maximum in metal–organic frameworks is a mathematical threshold in these formulas.

Sources: [Thommes et al. (2015), §2](https://doi.org/10.1515/pac-2014-1117) and
[Murray, Dincă and Long (2009), “Excess versus total uptake”](https://doi.org/10.1039/b802256a).
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.SurfaceExcessAdsorption

open Filter Topology

/-- A homogeneous reference gas at concentration `c_g` in the volume `V_g` up to the Gibbs
surface contains `c_g * V_g`. Physically `0 ≤ c_g` and `0 ≤ V_g`; the product is defined for
all real arguments. -/
noncomputable def homogeneousGasAmount (c_g V_g : ℝ) : ℝ := c_g * V_g

/-- The surface excess is the total amount introduced minus the homogeneous reference amount:
`n - c_g * V_g`. Physical amounts have `0 ≤ n`, `0 ≤ c_g` and `0 ≤ V_g`; the formula is
defined for all reals and its value can be negative even for physical inputs. -/
noncomputable def surfaceExcessAmount (n c_g V_g : ℝ) : ℝ := n - homogeneousGasAmount c_g V_g

/-- For an aligned dividing surface, the absolute adsorbed amount is `σ + c_g * V_a`.
Physically `0 ≤ c_g`, `0 ≤ V_a`, and `V_a ≤ V_g` when the adsorption space lies in the void;
the excess `σ` can have either sign. The formula itself takes arbitrary real arguments. -/
noncomputable def absoluteAdsorbedAmount (σ c_g V_a : ℝ) : ℝ := σ + c_g * V_a

/-- For arbitrary real `n, c_g, V_g, V_a`, absolute uptake equals `n - c_g * (V_g - V_a)`.
When the Gibbs dividing surface coincides with the adsorbing surface, the adsorption space lies
inside the reference volume `V_g` (`0 ≤ V_a ≤ V_g`), and `0 ≤ c_g`, the term `c_g * (V_g - V_a)`
counts the bulk gas outside the adsorption space. The identity itself needs none of these
physical assumptions. -/
theorem absoluteAdsorbedAmount_eq_sub (n c_g V_g V_a : ℝ) :
    absoluteAdsorbedAmount (surfaceExcessAmount n c_g V_g) c_g V_a = n - c_g * (V_g - V_a) := by
  change n - c_g * V_g + c_g * V_a = _
  ring

/-- For all real `σ, c_g, V_a`, absolute uptake minus excess is exactly `c_g * V_a`.
No physical sign assumptions are needed for this signed difference. -/
theorem absoluteAdsorbedAmount_sub_excess (σ c_g V_a : ℝ) :
    absoluteAdsorbedAmount σ c_g V_a - σ = c_g * V_a :=
  add_sub_cancel_left σ _

/-- For arbitrary real `σ, c_g, V_a`, subtracting `c_g * V_a` from absolute uptake recovers
`σ`. This inverse conversion does not require a nonnegative density or adsorption volume. -/
theorem excess_eq_absoluteAdsorbedAmount_sub (σ c_g V_a : ℝ) :
    σ = absoluteAdsorbedAmount σ c_g V_a - c_g * V_a :=
  (add_sub_cancel_right σ _).symm

/-- If `0 ≤ c_g` and `0 ≤ V_a`, the computed surface excess is at most the absolute uptake.
The inequality holds for all real `n, V_g`; it does not require physical containment. -/
theorem surfaceExcessAmount_le_absolute (n c_g V_g V_a : ℝ) (hc : 0 ≤ c_g) (ha : 0 ≤ V_a) :
    surfaceExcessAmount n c_g V_g ≤
      absoluteAdsorbedAmount (surfaceExcessAmount n c_g V_g) c_g V_a :=
  le_add_of_nonneg_right (mul_nonneg hc ha)

/-- If `0 < c_g` and `0 < V_a`, the computed surface excess is strictly less than absolute
uptake, for all real `n, V_g` without a further physical volume constraint. -/
theorem surfaceExcessAmount_lt_absolute (n c_g V_g V_a : ℝ) (hc : 0 < c_g) (ha : 0 < V_a) :
    surfaceExcessAmount n c_g V_g <
      absoluteAdsorbedAmount (surfaceExcessAmount n c_g V_g) c_g V_a :=
  lt_add_of_pos_right _ (mul_pos hc ha)

/-- For `0 ≤ c_g`, `0 ≤ V_a` and `c_g * V_a ≤ ε`, the absolute value of the difference
between absolute uptake and excess is at most `ε`. The excess `σ` is any real number;
no pressure cutoff or independent sign hypothesis on `ε` is needed. -/
theorem abs_absoluteAdsorbedAmount_sub_excess_le (σ c_g V_a ε : ℝ) (hc : 0 ≤ c_g)
    (ha : 0 ≤ V_a) (hε : c_g * V_a ≤ ε) : |absoluteAdsorbedAmount σ c_g V_a - σ| ≤ ε := by
  rwa [absoluteAdsorbedAmount_sub_excess, abs_of_nonneg (mul_nonneg hc ha)]

/-- At any fixed real `V_a`, the difference between absolute uptake and excess tends to zero
as density tends to zero, for any real excess function `σ` (no continuity assumed). This is a
two-sided real limit and hence includes approach through physical nonnegative densities. -/
theorem tendsto_gap_density_zero (σ : ℝ → ℝ) (V_a : ℝ) :
    Tendsto (fun c => absoluteAdsorbedAmount (σ c) c V_a - σ c) (𝓝 0) (𝓝 0) := by
  simpa only [absoluteAdsorbedAmount_sub_excess, id_eq, zero_mul] using
    (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const V_a

/-- At any fixed real density `c_g`, the difference between absolute uptake and excess tends
to zero as adsorption volume tends to zero, for any real excess function `σ`. No continuity or
sign hypothesis is needed; in particular the limit holds from physical nonnegative volumes. -/
theorem tendsto_gap_volume_zero (σ : ℝ → ℝ) (c_g : ℝ) :
    Tendsto (fun v => absoluteAdsorbedAmount (σ v) c_g v - σ v) (𝓝 0) (𝓝 0) := by
  simpa only [absoluteAdsorbedAmount_sub_excess, id_eq, mul_zero] using
    (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul c_g

/-- At fixed `n, c_g`, replacing `V_g` by `V_g + d` changes the excess by `-c_g * d`.
This holds for all real inputs, without assuming either reference volume is physical. -/
theorem surfaceExcessAmount_shift_sub (n c_g V_g d : ℝ) :
    surfaceExcessAmount n c_g (V_g + d) - surfaceExcessAmount n c_g V_g = -c_g * d := by
  change (n - c_g * (V_g + d)) - (n - c_g * V_g) = _
  ring

/-- For fixed real `n, c_g`, two volume conventions with `g₁ - a₁ = g₂ - a₂` give the same
absolute uptake. In the physical regime these differences are the exterior gas volume;
no sign or containment condition is needed for the equality. -/
theorem absoluteAdsorbedAmount_eq_of_exterior_eq (n c_g g₁ a₁ g₂ a₂ : ℝ)
    (h : g₁ - a₁ = g₂ - a₂) :
    absoluteAdsorbedAmount (surfaceExcessAmount n c_g g₁) c_g a₁ =
      absoluteAdsorbedAmount (surfaceExcessAmount n c_g g₂) c_g a₂ := by
  rw [absoluteAdsorbedAmount_eq_sub, absoluteAdsorbedAmount_eq_sub, h]

/-- If absolute uptake is at most `M`, `0 < V_a` and `M / V_a < c_g`, then the excess `σ` is
strictly negative. The affine formula needs no further hypothesis on `M, c_g` or `σ`; in
particular the conclusion is compatible with a positive absolute uptake. -/
theorem excess_neg_of_density_gt (σ c_g V_a M : ℝ) (hA : absoluteAdsorbedAmount σ c_g V_a ≤ M)
    (ha : 0 < V_a) (hc : M / V_a < c_g) : σ < 0 := by
  calc
    σ = absoluteAdsorbedAmount σ c_g V_a - c_g * V_a := excess_eq_absoluteAdsorbedAmount_sub ..
    _ < 0 := sub_neg.mpr (hA.trans_lt ((div_lt_iff₀ ha).mp hc))

/-- For two states with real excesses `σ₁, σ₂`, densities `c₁, c₂` and adsorption volumes
`a₁, a₂`, the excess change equals the absolute-uptake change minus the correction change.
This signed identity applies at any two pressures and requires no physical sign hypotheses. -/
theorem excess_change (σ₁ c₁ a₁ σ₂ c₂ a₂ : ℝ) :
    σ₂ - σ₁ = (absoluteAdsorbedAmount σ₂ c₂ a₂ - absoluteAdsorbedAmount σ₁ c₁ a₁) -
      (c₂ * a₂ - c₁ * a₁) := by
  unfold absoluteAdsorbedAmount
  ring

/-- For any two real states, the second excess is lower exactly when the correction increase
`c₂ * a₂ - c₁ * a₁` exceeds the absolute-uptake increase. The intended ordering is by
increasing pressure, but the equivalence itself needs no pressure or physical sign assumption. -/
theorem excess_lt_iff (σ₁ c₁ a₁ σ₂ c₂ a₂ : ℝ) :
    σ₂ < σ₁ ↔ absoluteAdsorbedAmount σ₂ c₂ a₂ - absoluteAdsorbedAmount σ₁ c₁ a₁ <
      c₂ * a₂ - c₁ * a₁ := by
  rw [← sub_neg, excess_change σ₁ c₁ a₁ σ₂ c₂ a₂, sub_neg]

/-- On any set `I` of real pressures, suppose absolute uptake equals the constant `A` on `I`
and `p ↦ c p * v p` is strictly increasing on `I`. Then excess `σ` is strictly decreasing on
`I`. No physical sign conditions, continuity, or interval endpoints are assumed. -/
theorem strictAntiOn_excess_of_constant_absolute (I : Set ℝ) (σ c v : ℝ → ℝ) (A : ℝ)
    (hA : ∀ p ∈ I, absoluteAdsorbedAmount (σ p) (c p) (v p) = A)
    (hcv : StrictMonoOn (fun p => c p * v p) I) : StrictAntiOn σ I := by
  intro p hp q hq hpq
  apply (excess_lt_iff (σ p) (c p) (v p) (σ q) (c q) (v q)).2
  rw [hA p hp, hA q hq, sub_self, sub_pos]
  exact hcv hp hq hpq

/-- For `0 < m`, dividing the total amount and the gas reference volume by mass `m` gives
`(1 / m)` times the original excess. Density is unchanged. There are no physical sign or
volume hypotheses on the real inputs `n, c_g, V_g`. -/
theorem surfaceExcessAmount_div_mass (n c_g V_g m : ℝ) (hm : 0 < m) :
    surfaceExcessAmount (n / m) c_g (V_g / m) = (1 / m) * surfaceExcessAmount n c_g V_g := by
  rw [one_div_mul_eq_div, eq_div_iff hm.ne']
  change (n / m - c_g * (V_g / m)) * m = n - c_g * V_g
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hm.ne', div_mul_cancel₀ _ hm.ne']

/-- For `0 < m`, dividing `n, V_g, V_a` by mass `m` at fixed density gives `(1 / m)` times
the original absolute uptake. Apart from positive physical mass, all inputs may be arbitrary
reals; neither volume containment nor a sign hypothesis on the excess is required. -/
theorem absoluteAdsorbedAmount_div_mass (n c_g V_g V_a m : ℝ) (hm : 0 < m) :
    absoluteAdsorbedAmount (surfaceExcessAmount (n / m) c_g (V_g / m)) c_g (V_a / m) =
      (1 / m) * absoluteAdsorbedAmount (surfaceExcessAmount n c_g V_g) c_g V_a := by
  rw [surfaceExcessAmount_div_mass _ _ _ _ hm]
  simp only [absoluteAdsorbedAmount, one_div_mul_eq_div, add_div, mul_div_assoc]

end Domains.Chemistry.Adsorption.SurfaceExcessAdsorption
