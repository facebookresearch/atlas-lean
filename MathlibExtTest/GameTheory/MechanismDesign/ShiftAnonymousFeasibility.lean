/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ShiftAnonymousFeasibility
import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing
import MathlibExt.GameTheory.MechanismDesign.ChopFeasibility
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Tests for feasibility after the shift step (Lemma 8, Analysis III)

The instance: a special equal-revenue buyer of mass `r₀ = 1/2` (the law of `(1/2)(1 - q)`) and one
buyer with the curve `r(q) = min (2q) (1 - q)`, nondecreasing on `[0, 1/3]` and linear from
`(1/3, 2/3)` to `(1, 0)`, so its monopoly price is `2`. The cut `z = 1/4` has `r(1/4) = 1/2` and
`r₀ + r(1/4) = 1`. The shifted instance has a special buyer of mass `1` (the law of `1 - q`) and
the curve `shift r (1/3) (1/4)`, which is `2q` on `[0, 1/12]` and `(2/11)(1 - q)` above.

* The original instance earns `p (3p + 1) / ((2p + 1)(p + 1)) ≤ 1` on `T = (1, 2]`.
* Case II on `T`: the shifted instance earns no more than the original there.
* Case I above `θ = 2`: the shifted curve lies below `2q`, so at `p > 2` the shifted instance earns
  `p / (p + 1) < 1`. Control: at `p = 2 = θ` the unshifted curve still sells with probability
  `1/3`, and its instance with the mass-`1` special buyer earns `10/9`.
* Together: the shifted instance earns at most `1` at every price `p > 1`.
* Receipts at `p = θ = 2`: the original instance earns `14/15`, the shifted one `7/9`; the
  shifted curve still sells with probability `1/12` at this tie, so the Case I value `2/3` does
  not hold at `p = θ`.
-/

open MeasureTheory Set Filter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.ShiftAnonymousFeasibility

private lemma concave_affine (s t : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + t * q) :=
  (concaveOn_const s (convex_Icc 0 1)).add ((LinearMap.mul ℝ ℝ t).concaveOn (convex_Icc 0 1))

/-- The curve `min (2q) (1 - q)`. -/
private noncomputable def r (q : ℝ) : ℝ := min (2 * q) (1 - q)

private lemma r_concave : ConcaveOn ℝ (Icc 0 1) r := by
  refine ((concave_affine 0 2).inf (concave_affine 1 (-1))).congr fun q _ => ?_
  change min (0 + 2 * q) (1 + -1 * q) = min (2 * q) (1 - q)
  congr 1 <;> ring

private lemma r_cont : ContinuousOn r (Icc 0 1) := by unfold r; fun_prop

private lemma r_mono : MonotoneOn r (Icc 0 (1 / 3)) := by
  intro x hx y hy hxy
  simp only [r]
  rw [min_eq_left (by linarith [hx.2]), min_eq_left (by linarith [hy.2])]
  linarith

private lemma r_third : r (1 / 3) = 2 / 3 := by norm_num [r]
private lemma r_quarter : r (1 / 4) = 1 / 2 := by norm_num [r]

private lemma r_lin : ∀ q ∈ Icc (1 / 3 : ℝ) 1, r q = r (1 / 3) * (1 - q) / (1 - 1 / 3) := by
  intro q hq
  rw [r_third]
  simp only [r]
  rw [min_eq_right (by linarith [hq.1])]
  field_simp
  ring

private lemma real_Iio_equalRevenue {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    (valueLaw fun q => c * (1 - q)).real (Iio p) = p / (p + c) := by
  have hcc : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => c * (1 - q)) :=
    (concave_affine c (-c)).congr fun q _ => by ring
  have hct : ContinuousOn (fun q : ℝ => c * (1 - q)) (Icc 0 1) := by fun_prop
  rw [valueLaw_real_Iio hcc hct (by simpa using hc), sellQuantile_equalRevenue hc hp]
  have : p + c ≠ 0 := by linarith
  field_simp
  ring

private lemma r_Iio {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    (valueLaw r).real (Iio p) = p / (p + 1) := by
  rw [real_Iio_valueLaw_of_linearTail (a := 1 / 3) r_concave r_cont (by norm_num [r])
    (by norm_num) (by norm_num) r_lin (by rw [r_third]; norm_num) hp
    (by rw [r_third]; linarith), r_third]
  norm_num

/-- The original instance. -/
private noncomputable abbrev old : Fin 2 → Measure ℝ :=
  Fin.cons (valueLaw fun q => (1 / 2 : ℝ) * (1 - q)) fun _ : Fin 1 => valueLaw r

/-- The shifted instance. -/
private noncomputable abbrev new : Fin 2 → Measure ℝ :=
  Fin.cons (valueLaw fun q => (1 : ℝ) * (1 - q))
    fun _ : Fin 1 => valueLaw (shift r (1 / 3) (1 / 4))

private instance (i : Fin 2) : IsProbabilityMeasure (old i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change IsProbabilityMeasure (valueLaw fun q => (1 / 2 : ℝ) * (1 - q)); infer_instance
  · change IsProbabilityMeasure (valueLaw r); infer_instance

private instance (i : Fin 2) : IsProbabilityMeasure (new i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change IsProbabilityMeasure (valueLaw fun q => (1 : ℝ) * (1 - q)); infer_instance
  · change IsProbabilityMeasure (valueLaw (shift r (1 / 3) (1 / 4))); infer_instance

/-- The original instance earns at most `1` on `(1, 2]`. -/
private lemma old_feasible {p : ℝ} (hp : p ∈ Ioc (1 : ℝ) 2) :
    ∫ v, anonymousReceipt p v ∂Measure.pi old ≤ 1 := by
  have hp0 : 0 < p := by linarith [hp.1]
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  simp only [old, Fin.cons_zero, Fin.cons_one]
  rw [real_Iio_equalRevenue (by norm_num) hp0, r_Iio hp0 hp.2]
  have h1 : 0 < p + 1 / 2 := by linarith
  have h2 : 0 < p + 1 := by linarith
  rw [show p * (1 - p / (p + 1 / 2) * (p / (p + 1))) = p * (3 * p + 1) / ((2 * p + 1) * (p + 1)) by
    field_simp; ring, div_le_one (by positivity)]
  nlinarith [hp.1, hp.2]

/-- **Case II on `(1, 2]`.** -/
theorem new_le_old {p : ℝ} (hp : p ∈ Ioc (1 : ℝ) 2) :
    ∫ v, anonymousReceipt p v ∂Measure.pi new ≤ ∫ v, anonymousReceipt p v ∂Measure.pi old :=
  integral_anonymousReceipt_shift_le (valueLaw fun q => (1 / 2 : ℝ) * (1 - q))
    (valueLaw fun q => (1 : ℝ) * (1 - q)) (r := fun _ => r) (a := fun _ => 1 / 3)
    (z := fun _ => 1 / 4) (fun _ => r_concave) (fun _ => r_cont) (fun _ => by norm_num [r])
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => r_mono) (fun _ => r_lin)
    (fun _ => by rw [r_third]; norm_num) (fun _ => by norm_num) (fun _ => by norm_num) le_rfl
    (by rw [Fin.sum_univ_one, r_quarter]; norm_num) (T := Ioc 1 2) (fun x hx => hx.1)
    (fun p hp => real_Iio_equalRevenue (by norm_num) (by linarith [hp.1]))
    (fun p hp => real_Iio_equalRevenue zero_le_one (by linarith [hp.1]))
    (fun p hp _ => by rw [r_quarter]; linarith [hp.2])
    (fun _ _ => ⟨by rw [r_third]; norm_num, by rw [r_third]; norm_num⟩)
    (fun p hp => old_feasible hp) hp

/-- The shifted curve lies below `2q` on `[0, 1]`. -/
private lemma shift_le {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : shift r (1 / 3) (1 / 4) q ≤ 2 * q := by
  rcases le_total q (1 / 3 - 1 / 4) with h | h
  · rw [shift_eq_of_le r_concave (by norm_num) (by norm_num) (by norm_num) r_mono hq.1 h,
      r_quarter]
    simp only [r]
    rw [min_eq_left (by linarith)]
    linarith
  · rw [shift_eq_of_ge r_concave (by norm_num) (by norm_num) (by norm_num) r_mono h hq.2,
      r_third, r_quarter]
    rw [div_le_iff₀ (by norm_num)]
    nlinarith

/-- **Case I above `θ = 2`.** -/
theorem new_above {p : ℝ} (hp : 2 < p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi new = p * 1 / (p + 1) ∧ p * 1 / (p + 1) < 1 :=
  integral_anonymousReceipt_cons_eq_of_le_mul (valueLaw fun q => (1 : ℝ) * (1 - q))
    (s := fun _ => shift r (1 / 3) (1 / 4))
    (fun _ => concaveOn_shift r_concave (by norm_num) (by norm_num) (by norm_num) r_mono)
    (fun _ => continuousOn_shift r_cont (by norm_num) (by norm_num) (by norm_num))
    (fun _ => (shift_zero r_concave (by norm_num) (by norm_num) (by norm_num) r_mono).ge)
    one_pos (fun _ q hq => shift_le hq) hp (by linarith)
    (real_Iio_equalRevenue zero_le_one (by linarith))

/-- **The shifted instance earns at most `1` at every price `p > 1`.** -/
example {p : ℝ} (hp : 1 < p) : ∫ v, anonymousReceipt p v ∂Measure.pi new ≤ 1 := by
  rcases le_or_gt p 2 with h | h
  · exact (new_le_old ⟨hp, h⟩).trans (old_feasible ⟨hp, h⟩)
  · exact (new_above h).1 ▸ (new_above h).2.le

/-- Control for Case I: at `p = θ = 2` the unshifted curve still sells, with probability `1/3`,
and the instance of the mass-`1` special buyer with that curve earns `10/9 > 1`, not
`2 / (2 + 1)`. -/
example : ∫ v, anonymousReceipt 2 v ∂Measure.pi
    (Fin.cons (valueLaw fun q => (1 : ℝ) * (1 - q)) fun _ : Fin 1 => valueLaw r :
      Fin 2 → Measure ℝ) = 10 / 9 := by
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure
      ((Fin.cons (valueLaw fun q => (1 : ℝ) * (1 - q)) fun _ : Fin 1 => valueLaw r :
        Fin 2 → Measure ℝ) i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change IsProbabilityMeasure (valueLaw fun q => (1 : ℝ) * (1 - q)); infer_instance
    · change IsProbabilityMeasure (valueLaw r); infer_instance
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  simp only [Fin.cons_zero, Fin.cons_one]
  rw [real_Iio_equalRevenue zero_le_one two_pos, r_Iio two_pos le_rfl]
  norm_num

/-! ### Receipts before and after the shift at `p = θ = 2` -/

private lemma shift_lin : ∀ q ∈ Icc (1 / 12 : ℝ) 1, shift r (1 / 3) (1 / 4) q =
    shift r (1 / 3) (1 / 4) (1 / 12) * (1 - q) / (1 - 1 / 12) := by
  intro q hq
  rw [shift_eq_of_ge r_concave (by norm_num) (by norm_num) (by norm_num) r_mono
      (by linarith [hq.1]) hq.2,
    shift_eq_of_ge r_concave (by norm_num) (by norm_num) (by norm_num) r_mono (by norm_num)
      (by norm_num), r_third, r_quarter]
  field_simp

private lemma shift_twelfth : shift r (1 / 3) (1 / 4) (1 / 12) = 1 / 6 := by
  rw [shift_eq_of_ge r_concave (by norm_num) (by norm_num) (by norm_num) r_mono (by norm_num)
    (by norm_num), r_third, r_quarter]
  norm_num

/-- Before: at `p = 2` the original market earns `2 (1 - (4/5)(2/3)) = 14/15`. After: the shifted
curve still sells with probability `1/12` at the tie `2 · (1/12) = 1/6`, and the shifted market
earns `2 (1 - (2/3)(11/12)) = 7/9`. So at `p = θ = 2` the Case I value `2/(2 + 1) = 2/3` is wrong
for the shifted market itself: Case I needs `p > θ`. -/
example : ∫ v, anonymousReceipt 2 v ∂Measure.pi old = 14 / 15 ∧
    ∫ v, anonymousReceipt 2 v ∂Measure.pi new = 7 / 9 ∧ (7 / 9 : ℝ) ≠ 2 * 1 / (2 + 1) := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
    simp only [old, Fin.cons_zero, Fin.cons_one]
    rw [real_Iio_equalRevenue (by norm_num) two_pos, r_Iio two_pos le_rfl]
    norm_num
  · rw [integral_anonymousReceipt_cons_valueLaw _ _
      (fun _ => concaveOn_shift r_concave (by norm_num) (by norm_num) (by norm_num) r_mono)
      (fun _ => continuousOn_shift r_cont (by norm_num) (by norm_num) (by norm_num))
      (fun _ => (shift_zero r_concave (by norm_num) (by norm_num) (by norm_num) r_mono).ge),
      Fin.prod_univ_one, real_Iio_equalRevenue zero_le_one two_pos,
      sellQuantile_of_linearTail (a := 1 / 12)
        (continuousOn_shift r_cont (by norm_num) (by norm_num) (by norm_num))
        (shift_zero r_concave (by norm_num) (by norm_num) (by norm_num) r_mono).ge
        (by norm_num) (by norm_num) shift_lin (by rw [shift_twelfth]; norm_num) two_pos
        (by rw [shift_twelfth]; norm_num), shift_twelfth]
    norm_num

#print axioms integral_anonymousReceipt_shift_le
#print axioms integral_anonymousReceipt_cons_eq_of_le_mul

end MathlibExtTest.GameTheory.MechanismDesign.ShiftAnonymousFeasibility
