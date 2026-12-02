/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Critical pore diameter for capillary condensation

Let `σ` be the van der Waals diameter of the adsorbate, `T_c` its critical temperature, and `T`
the adsorption temperature. Both temperatures are absolute. For `0 < σ` and `0 < T < T_c`, the
semi-empirical threshold `D_c = 4 * σ * T_c / (T_c - T)` separates continuous, reversible filling
in narrower pores from capillary condensation with hysteresis in wider pores. The model makes no
assignment at equality. Lean defines the formula on all reals and returns zero where the
denominator vanishes (`T = T_c`); that value is not a physical prediction. As a function of `T`,
the formula has a pole there exactly when `4 * σ * T_c ≠ 0`; otherwise it is identically zero.

For `σ > 0` and `T_c > 0`, the threshold increases strictly on `T < T_c`, equals `4 * σ` at
`T = 0`, exceeds `4 * σ` for `0 < T < T_c`, and tends to infinity as `T` approaches `T_c`
from below. At every `T ≠ T_c` its temperature derivative is `4 * σ * T_c / (T_c - T) ^ 2`,
which is positive for these parameters. In the physical regime the threshold scales linearly
with `σ` and decreases strictly with `T_c` at fixed `T`. Each `D > 4 * σ` occurs at the unique
physical temperature `T_c * (1 - 4 * σ / D)`.

Rieth, Yang, Wang and Dincă report `20.76 Å` for water at `25 °C`
([*ACS Central Science*, 2017](https://doi.org/10.1021/acscentsci.7b00186)). This is a cited
model value, not a value deduced here from exact water parameters.
-/

@[expose] public section

namespace Domains.Chemistry.Physisorption.CriticalPoreDiameter

open Filter Topology

/-- Let `σ` be the adsorbate's van der Waals diameter, `T_c` its critical temperature, and `T`
the adsorption temperature. For `0 < σ` and `0 < T < T_c`, the model's critical pore diameter is
`4 * σ * T_c / (T_c - T)`. This expression is defined for all real inputs in Lean and returns
zero where the denominator vanishes (`T = T_c`), outside the physical regime. -/
noncomputable def criticalPoreDiameter (σ T_c T : ℝ) : ℝ := 4 * σ * T_c / (T_c - T)

/-- At the endpoint `T = 0`, outside the open physical interval, the total formula gives
`4 * σ` for every real `σ` and every `T_c ≠ 0`. -/
@[simp] theorem criticalPoreDiameter_zero (σ : ℝ) {T_c : ℝ} (hc : T_c ≠ 0) :
    criticalPoreDiameter σ T_c 0 = 4 * σ := by
  simpa only [criticalPoreDiameter, sub_zero] using mul_div_cancel_right₀ (4 * σ) hc

/-- For real `σ`, `T_c ≠ 0`, and `T < T_c`, the total rational formula can be written using
reduced temperature as `4 * σ / (1 - T / T_c)`. This includes `0 < σ` and `0 < T < T_c`. -/
theorem criticalPoreDiameter_eq_reduced (σ : ℝ) {T_c T : ℝ} (hc : T_c ≠ 0) (hT : T < T_c) :
    criticalPoreDiameter σ T_c T = 4 * σ / (1 - T / T_c) := by
  unfold criticalPoreDiameter
  field_simp [hc, sub_ne_zero.mpr hT.ne']

/-- For a pore of diameter `D`, if `T < T_c` then the narrower and wider sides of the total
threshold are given by the two strict comparisons of `D * (T_c - T)` with `4 * σ * T_c`.
This algebra holds for all real `D, σ`; for `D > 0`, `σ > 0`, and `0 < T < T_c` the model
interprets these sides as reversible filling and hysteretic condensation, respectively. -/
theorem criticalPoreDiameter_threshold_iff (D σ : ℝ) {T_c T : ℝ} (hT : T < T_c) :
    (D < criticalPoreDiameter σ T_c T ↔ D * (T_c - T) < 4 * σ * T_c) ∧
    (criticalPoreDiameter σ T_c T < D ↔ 4 * σ * T_c < D * (T_c - T)) :=
  ⟨lt_div_iff₀ (sub_pos.mpr hT), div_lt_iff₀ (sub_pos.mpr hT)⟩

/-- For `0 < σ` and `0 < T_c`, the total formula is strictly increasing in `T` on `T < T_c`,
a larger interval than the physical interval `0 < T < T_c`. -/
theorem criticalPoreDiameter_strictMonoOn_Iio {σ T_c : ℝ} (hσ : 0 < σ) (hc : 0 < T_c) :
    StrictMonoOn (criticalPoreDiameter σ T_c) (Set.Iio T_c) := by
  intro a _ b hb hab
  exact div_lt_div_of_pos_left (by positivity) (sub_pos.mpr hb) (sub_lt_sub_left hab _)

/-- For `0 < σ` and `0 < T_c`, the total formula restricts to a strictly increasing function
of adsorption temperature on the physical interval `0 < T < T_c`. -/
theorem criticalPoreDiameter_strictMonoOn_Ioo {σ T_c : ℝ} (hσ : 0 < σ) (hc : 0 < T_c) :
    StrictMonoOn (criticalPoreDiameter σ T_c) (Set.Ioo 0 T_c) :=
  (criticalPoreDiameter_strictMonoOn_Iio hσ hc).mono Set.Ioo_subset_Iio_self

/-- If `0 < σ` and `0 < T < T_c`, the total formula gives a physical critical diameter
strictly greater than `4 * σ`. The lower bound is attained only at the excluded endpoint
`T = 0` on the branch `T < T_c`. -/
theorem four_mul_lt_criticalPoreDiameter {σ T_c T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (hTc : T < T_c) : 4 * σ < criticalPoreDiameter σ T_c T := by
  have hc := hT.trans hTc
  rw [← criticalPoreDiameter_zero σ hc.ne']
  exact criticalPoreDiameter_strictMonoOn_Iio hσ hc hc hTc hT

/-- For any real `σ` and `T_c`, if `T ≠ T_c` then the denominator is nonzero and the total
formula has temperature derivative `4 * σ * T_c / (T_c - T) ^ 2`. This includes, but does not
require, the physical conditions `0 < σ` and `0 < T < T_c`. -/
theorem hasDerivAt_criticalPoreDiameter (σ T_c : ℝ) {T : ℝ} (hT : T ≠ T_c) :
    HasDerivAt (criticalPoreDiameter σ T_c) (4 * σ * T_c / (T_c - T) ^ 2) T := by
  unfold criticalPoreDiameter
  simpa using (hasDerivAt_const T (4 * σ * T_c)).fun_div
    ((hasDerivAt_id T).const_sub T_c) (sub_ne_zero.mpr hT.symm)

/-- For `0 < σ`, `0 < T_c`, and `T ≠ T_c`, the temperature derivative of the total formula is
strictly positive, both on the physical interval `0 < T < T_c` and elsewhere off the pole. -/
theorem deriv_criticalPoreDiameter_pos {σ T_c T : ℝ} (hσ : 0 < σ) (hc : 0 < T_c)
    (hT : T ≠ T_c) : 0 < deriv (criticalPoreDiameter σ T_c) T := by
  rw [(hasDerivAt_criticalPoreDiameter σ T_c hT).deriv]
  exact div_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hT.symm))

/-- For `0 < σ` and `0 < T_c`, the physical diameter tends to positive infinity as `T` tends
to `T_c` from below. This one-sided limit does not use the total formula's value at `T_c`. -/
theorem tendsto_criticalPoreDiameter_atTop {σ T_c : ℝ} (hσ : 0 < σ) (hc : 0 < T_c) :
    Tendsto (criticalPoreDiameter σ T_c) (𝓝[<] T_c) atTop := by
  have hgap : Tendsto (fun t => T_c - t) (𝓝[<] T_c) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hid : Tendsto (fun t : ℝ => t) (𝓝[<] T_c) (𝓝 T_c) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using (tendsto_const_nhds (x := T_c)).sub hid
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < T_c) using sub_pos.mpr ht
  unfold criticalPoreDiameter
  simpa only [div_eq_mul_inv, Function.comp_def] using
    (tendsto_inv_nhdsGT_zero.comp hgap).const_mul_atTop (show 0 < 4 * σ * T_c by positivity)

/-- For all real `k, σ, T_c, T`, multiplying `σ` by `k` multiplies the total formula by `k`.
For `0 < σ`, `0 < T < T_c`, and `0 < k`, both sides describe physical diameters. -/
theorem criticalPoreDiameter_mul_sigma (k σ T_c T : ℝ) :
    criticalPoreDiameter (k * σ) T_c T = k * criticalPoreDiameter σ T_c T := by
  unfold criticalPoreDiameter
  ring

/-- If `0 < T < T_c`, the total formula is strictly increasing in `σ` on the whole real line,
and in particular on the physical range `0 < σ`. -/
theorem criticalPoreDiameter_strictMono_sigma {T_c T : ℝ} (hT : 0 < T) (hTc : T < T_c) :
    StrictMono (fun σ => criticalPoreDiameter σ T_c T) := by
  intro a b hab
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hab (by norm_num)) (hT.trans hTc)) (sub_pos.mpr hTc)

/-- For fixed `0 < σ` and `0 < T`, the total formula is strictly decreasing in `T_c` on the
physical range `T < T_c`: if `T < a < b`, the diameter at `b` is less than that at `a`. -/
theorem criticalPoreDiameter_strictAntiOn_criticalTemp {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    StrictAntiOn (fun c => criticalPoreDiameter σ c T) (Set.Ioi T) := by
  intro a ha b hb hab
  simp only [criticalPoreDiameter, mul_div_assoc]
  apply mul_lt_mul_of_pos_left _ (show 0 < 4 * σ by positivity)
  apply (div_lt_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)).2
  nlinarith only [mul_pos hT (sub_pos.mpr hab)]

/-- If `0 < σ`, `0 < T_c`, and `4 * σ < D`, the inverse temperature `T_c * (1 - 4 * σ / D)`
lies strictly between `0` and `T_c`. Thus inversion yields a physical input to the total formula. -/
theorem temperature_mem_Ioo_of_four_mul_lt {σ T_c D : ℝ} (hσ : 0 < σ) (hc : 0 < T_c)
    (hD : 4 * σ < D) : T_c * (1 - 4 * σ / D) ∈ Set.Ioo 0 T_c := by
  have h4 : 0 < 4 * σ := by positivity
  have hd : 0 < D := h4.trans hD
  exact ⟨mul_pos hc (sub_pos.mpr ((div_lt_one hd).2 hD)),
    mul_lt_of_lt_one_right hc (sub_lt_self 1 (div_pos h4 hd))⟩

/-- If `0 < σ`, `0 < T_c`, and `4 * σ < D`, evaluating the total formula at the physical
inverse temperature `T_c * (1 - 4 * σ / D)` gives exactly `D`. -/
theorem criticalPoreDiameter_temperature {σ T_c D : ℝ} (hσ : 0 < σ) (hc : 0 < T_c)
    (hD : 4 * σ < D) : criticalPoreDiameter σ T_c (T_c * (1 - 4 * σ / D)) = D := by
  have hgap := (temperature_mem_Ioo_of_four_mul_lt hσ hc hD).2
  have hd : D ≠ 0 := ((show 0 < 4 * σ by positivity).trans hD).ne'
  apply (div_eq_iff (sub_ne_zero.mpr hgap.ne')).2
  field_simp
  ring

/-- If `0 < σ`, `0 < T_c`, `T < T_c`, and `4 * σ < D`, the total formula equals `D` if
and only if `T = T_c * (1 - 4 * σ / D)`. Positivity of `T` need not be assumed: the inverse
already lies in the physical interval `0 < T < T_c`. -/
theorem criticalPoreDiameter_eq_iff {σ T_c T D : ℝ} (hσ : 0 < σ) (hc : 0 < T_c)
    (hT : T < T_c) (hD : 4 * σ < D) :
    criticalPoreDiameter σ T_c T = D ↔ T = T_c * (1 - 4 * σ / D) := by
  have hInv := criticalPoreDiameter_temperature hσ hc hD
  have hTc := (temperature_mem_Ioo_of_four_mul_lt hσ hc hD).2
  simpa only [hInv] using (criticalPoreDiameter_strictMonoOn_Iio hσ hc).injOn.eq_iff hT hTc

end Domains.Chemistry.Physisorption.CriticalPoreDiameter
