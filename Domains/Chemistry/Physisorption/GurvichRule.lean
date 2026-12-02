/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# The Gurvich rule for pore volume

The rule assigns a volume to a limiting vapor uptake by assuming that the pores fill with liquid
at its **bulk density at the measurement temperature**. Total uptake gives total volume; uptake
per unit adsorbent mass gives specific volume. The physical inputs are a nonnegative limiting
uptake and a positive bulk liquid molar volume. The product is defined for all real inputs;
its algebraic properties do not establish that an isotherm measures pore volume.

For micropores, read the uptake from a virtually horizontal Type I plateau. External surface area
or mesopores can tilt the plateau, making this reading unreliable. For a mesoporous solid free of
macropores, read the nearly flat Type IV isotherm near saturation (for example, at relative
pressure 0.95). If macropores prevent leveling near saturation, that reading does not give total
pore volume. Even with a plateau, confinement can change the molar volume. The last two theorems
compare a specified effective volume to the bulk estimate; they do not predict confinement effects.

Source: M. Thommes et al., “Physisorption of gases, with special reference to the evaluation of
surface area and pore size distribution (IUPAC Technical Report)”, *Pure Appl. Chem.* 87 (2015),
1051–1069, [§§6.2 and 7.1](https://doi.org/10.1515/pac-2014-1117).
-/

@[expose] public section

namespace Domains.Chemistry.Physisorption.GurvichRule

/-- The Gurvich pore volume is limiting uptake `n_p` times bulk liquid molar volume `V_ml`.
For `n_p ≥ 0` and `V_ml > 0`, this estimates pore volume if the adsorptive fills the pores at
bulk liquid density at the measurement temperature. Use a virtually horizontal Type I plateau for
micropores, or a nearly flat Type IV plateau near saturation for a mesoporous solid free of
macropores. Uptake in mol gives a total volume; uptake in mol per unit adsorbent mass gives a
specific volume. The product on arbitrary reals does not assert any of these physical conditions.

Source: Thommes et al., IUPAC Technical Report (2015),
[§6.2 (micropores) and §7.1 (mesopores)](https://doi.org/10.1515/pac-2014-1117). -/
noncomputable def gurvichPoreVolume (n_p V_ml : ℝ) : ℝ := n_p * V_ml

/-- For molar mass `M > 0` and bulk liquid density `ρ > 0` at the measurement temperature, `M / ρ`
is the bulk liquid molar volume. The quotient is defined on all reals, including `ρ = 0`, where
its value in Lean is zero and has no density-conversion interpretation. -/
noncomputable def gurvichMolarVolume (M ρ : ℝ) : ℝ := M / ρ

/-- Positive limiting uptake and positive bulk liquid molar volume give a positive estimate.
This sign result for the real product does not require an assumption about pore filling. -/
theorem gurvichPoreVolume_pos {n_p V_ml : ℝ} (hn : 0 < n_p) (hV : 0 < V_ml) :
    0 < gurvichPoreVolume n_p V_ml := mul_pos hn hV

/-- Zero uptake gives zero estimated volume for every real `V_ml`, not just for the positive
molar volume of a bulk liquid. -/
@[simp] theorem gurvichPoreVolume_zero (V_ml : ℝ) : gurvichPoreVolume 0 V_ml = 0 :=
  zero_mul V_ml

/-- At fixed bulk liquid molar volume `V_ml > 0`, the estimate is strictly increasing in uptake.
This holds on the whole real line, not just for nonnegative physical uptakes. -/
theorem gurvichPoreVolume_strictMono_uptake {V_ml : ℝ} (hV : 0 < V_ml) :
    StrictMono (fun n_p => gurvichPoreVolume n_p V_ml) :=
  fun _ _ h => mul_lt_mul_of_pos_right h hV

/-- At fixed limiting uptake `n_p > 0`, the estimate is strictly increasing in molar volume.
This compares any real molar-volume arguments; physical liquid molar volumes are positive. -/
theorem gurvichPoreVolume_strictMono_molarVolume {n_p : ℝ} (hn : 0 < n_p) :
    StrictMono (gurvichPoreVolume n_p) := fun _ _ h => mul_lt_mul_of_pos_left h hn

/-- For samples with the same bulk liquid molar volume, adding their total uptakes adds their
estimated volumes. The identity holds for all real `n₁`, `n₂`, `V_ml`; physical uptakes are
nonnegative and the bulk liquid molar volume is positive. -/
theorem gurvichPoreVolume_add (n₁ n₂ V_ml : ℝ) :
    gurvichPoreVolume (n₁ + n₂) V_ml = gurvichPoreVolume n₁ V_ml + gurvichPoreVolume n₂ V_ml :=
  add_mul ..

/-- Scaling uptake by a factor `k` scales the estimate by `k`. The identity holds for every real
`k`, `n_p`, `V_ml`; positive `k` describes a change of sample size at nonnegative uptake and
fixed positive bulk liquid molar volume. -/
theorem gurvichPoreVolume_scale (k n_p V_ml : ℝ) :
    gurvichPoreVolume (k * n_p) V_ml = k * gurvichPoreVolume n_p V_ml := mul_assoc ..

/-- For adsorbent mass `m > 0`, the volume estimated from uptake per unit mass is total estimated
volume divided by `m`. The equality holds for arbitrary real `n_p`, `V_ml`, not just for
nonnegative total uptake and positive bulk liquid molar volume. -/
theorem gurvichPoreVolume_per_mass (n_p V_ml : ℝ) {m : ℝ} (hm : 0 < m) :
    gurvichPoreVolume (n_p / m) V_ml = gurvichPoreVolume n_p V_ml / m := by
  apply (eq_div_iff hm.ne').2
  change n_p / m * V_ml * m = n_p * V_ml
  rw [mul_right_comm, div_mul_cancel₀ _ hm.ne']

/-- Dividing the estimate by `V_ml ≠ 0` recovers the uptake. The inversion holds for every real
uptake, even outside the physical regime `n_p ≥ 0`, `V_ml > 0`. -/
theorem uptake_eq_gurvichPoreVolume_div (n_p : ℝ) {V_ml : ℝ} (hV : V_ml ≠ 0) :
    n_p = gurvichPoreVolume n_p V_ml / V_ml := (mul_div_cancel_right₀ n_p hV).symm

/-- Dividing the estimate by `n_p ≠ 0` recovers `V_ml`. The algebra permits either sign for both
inputs; a nonzero physical uptake and a bulk liquid molar volume are both positive. -/
theorem molarVolume_eq_gurvichPoreVolume_div {n_p : ℝ} (V_ml : ℝ) (hn : n_p ≠ 0) :
    V_ml = gurvichPoreVolume n_p V_ml / n_p := (mul_div_cancel_left₀ V_ml hn).symm

/-- Two adsorbents measured with the same adsorptive at the same temperature share `V_ml`. Their
estimated-volume ratio equals their uptake ratio, comparing either two totals or two specific
quantities. Algebraically only `V_ml ≠ 0` and `n₂ ≠ 0` are assumed, with `n₁` arbitrary;
physically `V_ml > 0`, `n₁ ≥ 0` and the reference uptake `n₂` is positive. -/
theorem gurvichPoreVolume_ratio (n₁ : ℝ) {n₂ V_ml : ℝ} (hV : V_ml ≠ 0) (hn₂ : n₂ ≠ 0) :
    gurvichPoreVolume n₁ V_ml / gurvichPoreVolume n₂ V_ml = n₁ / n₂ := by
  apply (div_eq_div_iff (mul_ne_zero hn₂ hV) hn₂).2
  change n₁ * V_ml * n₂ = n₁ * (n₂ * V_ml)
  ac_rfl

/-- With `n_p ≥ 0`, molar mass `M > 0` and bulk liquid density `ρ > 0`, the Gurvich estimate is
mass uptake `n_p * M` divided by `ρ`. The algebraic identity holds for all three real arguments;
Lean's total division does not give a physical volume at zero density. -/
theorem gurvichPoreVolume_from_density (n_p M ρ : ℝ) :
    gurvichPoreVolume n_p (gurvichMolarVolume M ρ) = (n_p * M) / ρ := (mul_div_assoc ..).symm

/-- If `n_p > 0` and `V_eff ≠ V_ml`, the volume obtained with the effective confined molar volume
differs from the bulk estimate. Both molar volumes are positive physically, but neither sign is
needed here. In particular, agreement with the bulk liquid is not inferred from the plateau. -/
theorem confined_volume_ne_gurvichPoreVolume {n_p V_eff V_ml : ℝ} (hn : 0 < n_p)
    (hne : V_eff ≠ V_ml) : n_p * V_eff ≠ gurvichPoreVolume n_p V_ml :=
  (gurvichPoreVolume_strictMono_molarVolume hn).injective.ne hne

/-- For `n_p > 0` and `V_ml > 0`, the absolute volume difference **relative to the bulk
estimate** is `|V_eff - V_ml| / V_ml`, not a difference relative to the confined volume.
The formula holds for every real `V_eff`, including equality with `V_ml`; a physical confined
molar volume is positive. -/
theorem gurvichPoreVolume_relative_deviation {n_p V_ml : ℝ} (V_eff : ℝ) (hn : 0 < n_p)
    (hV : 0 < V_ml) :
    |n_p * V_eff - gurvichPoreVolume n_p V_ml| / gurvichPoreVolume n_p V_ml =
      |V_eff - V_ml| / V_ml := by
  apply (div_eq_div_iff (gurvichPoreVolume_pos hn hV).ne' hV.ne').2
  simp only [gurvichPoreVolume, ← mul_sub, abs_mul, abs_of_pos hn]
  ac_rfl

end Domains.Chemistry.Physisorption.GurvichRule
