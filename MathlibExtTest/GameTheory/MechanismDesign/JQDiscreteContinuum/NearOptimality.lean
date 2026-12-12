/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.NearOptimality
import MathlibExt.GameTheory.MechanismDesign.JQTriangularVirtualLaw
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiFunctions
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The objective loss for one triangular buyer

The buyer is the triangular law `TRI(3, 1/10)` (`triLaw` with top value `3` and scale `1/3`, atom
mass `1/10`). Its virtual-value law `triangularVirtualLaw` puts mass `1/10` at `3` and `9/10` at
`-1/3`. Following the paper's left-continuous convention, `D(x) = P[Φ < x]`
(`triangularVirtualLaw_real_Iio`): `0` for `x ≤ -1/3`, `9/10` for `-1/3 < x ≤ 3` and `1` for
`x > 3`. The right-continuous representative `P[Φ ≤ x]` differs from it at `-1/3` and at `3`
only, and the objective integrals are the same for both.

With `ε = 1/2` and `u* = R⁻¹(1/2) ∈ (2, 3)`:

* the premises of `preprocessing_loss_le` hold with tail bounds taken from the value law:
  `a = x (1 - F(x)) / F(x) = 1/3` for `F(x) = P[v < x]` at `x = 2` and at `x = u*` (both at most
  `3`), so `ln(1 + a) = ln(4/3)`, at most `R(2)` and at most `ε`;
* the (P1) objective `2 + ∫₁^∞ (1 - D)` is `2 + 1/5` before preprocessing and `2 + 1/10` after,
  a loss of `1/10`, within the bound `5ε`;
* The dilation estimate in the proof of Lemma 14 holds with equality, `1/5 - 1/10 = (ε / (1
+ ε)) · ∫₀^∞ (1 - D) = (1/3)(3/10)`, so
  `ε / 2` in place of `ε / (1 + ε)` is false.

A separate example with abstract functions shows the tail estimate can fail for `ε > 1`.
-/

open Real Set Filter Topology MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing (TriParam triLaw triLaw_Iio_toReal
  triangularVirtualLaw triangularVirtualLaw_real_Iio triangularVirtualLaw_real_Iic)

namespace NearOptimalityTest

/-- `TRI(3, 1/10)`: top value `3`, scale `1/3`. -/
noncomputable def θ₃ : TriParam := ⟨3, 1 / 3, by norm_num, by norm_num⟩

/-- The virtual-value distribution function `P[Φ < x]` (left-continuous). -/
noncomputable def D (x : ℝ) : ℝ := (triangularVirtualLaw θ₃).real (Iio x)

/-- The right-continuous representative `P[Φ ≤ x]`. -/
noncomputable def Dr (x : ℝ) : ℝ := (triangularVirtualLaw θ₃).real (Iic x)

/-- One buyer. -/
noncomputable def Ds : Fin 1 → ℝ → ℝ := fun _ => D

lemma D_mem (x : ℝ) : D x ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

lemma D_mono : Monotone D := fun _ _ h => measureReal_mono (Iio_subset_Iio h)

lemma prod_Ds (x : ℝ) : ∏ i ∈ (Finset.univ : Finset (Fin 1)), Ds i x = D x := by
  simp [Ds]

lemma D_eq (x : ℝ) : D x = if x ≤ -1 / 3 then 0 else if x ≤ 3 then 9 / 10 else 1 := by
  rw [D, triangularVirtualLaw_real_Iio]
  simp only [θ₃]
  norm_num

lemma Dr_eq (x : ℝ) : Dr x = if x < -1 / 3 then 0 else if x < 3 then 9 / 10 else 1 := by
  rw [Dr, triangularVirtualLaw_real_Iic]
  simp only [θ₃]
  norm_num

/-- **Negative control.** The two conventions differ at the atom `3`. -/
example : D 3 = 9 / 10 ∧ Dr 3 = 1 := by
  rw [D_eq, Dr_eq]; norm_num

/-- Above `-1/3`, `1 - D` is `1/10` up to `3` and `0` above `3`. -/
lemma one_sub_D {x : ℝ} (hx : -1 / 3 < x) :
    1 - D x = (Iic (3 : ℝ)).indicator (fun _ => (1 / 10 : ℝ)) x := by
  rw [D_eq, ite_eq_right (not_le.2 hx)]
  by_cases h : x ≤ 3
  · rw [ite_eq_left h, indicator_of_mem (show x ∈ Iic (3 : ℝ) from h)]; norm_num
  · rw [ite_eq_right h, indicator_of_notMem (show x ∉ Iic (3 : ℝ) from h)]; norm_num

lemma one_sub_Dr {x : ℝ} (hx : -1 / 3 ≤ x) :
    1 - Dr x = (Iio (3 : ℝ)).indicator (fun _ => (1 / 10 : ℝ)) x := by
  rw [Dr_eq, ite_eq_right (not_lt.2 hx)]
  by_cases h : x < 3
  · rw [ite_eq_left h, indicator_of_mem (show x ∈ Iio (3 : ℝ) from h)]; norm_num
  · rw [ite_eq_right h, indicator_of_notMem (show x ∉ Iio (3 : ℝ) from h)]; norm_num

lemma one_sub_D_dilate {x : ℝ} (hx : 0 ≤ x) :
    1 - D ((1 + 1 / 2) * x) = (Iic (2 : ℝ)).indicator (fun _ => (1 / 10 : ℝ)) x := by
  rw [one_sub_D (by nlinarith)]
  by_cases h : x ≤ 2
  · rw [indicator_of_mem (show (1 + 1 / 2) * x ∈ Iic (3 : ℝ) by simp only [mem_Iic]; linarith),
      indicator_of_mem (show x ∈ Iic (2 : ℝ) from h)]
  · rw [indicator_of_notMem (show (1 + 1 / 2) * x ∉ Iic (3 : ℝ) by simp only [mem_Iic]; linarith),
      indicator_of_notMem (show x ∉ Iic (2 : ℝ) from h)]

lemma integral_indicator_Iic {a c : ℝ} (hac : a ≤ c) :
    ∫ x in Ioi a, (Iic c).indicator (fun _ => (1 / 10 : ℝ)) x = (c - a) / 10 := by
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le hac, smul_eq_mul]
  ring

lemma integral_indicator_Iio {a c : ℝ} (hac : a ≤ c) :
    ∫ x in Ioi a, (Iio c).indicator (fun _ => (1 / 10 : ℝ)) x = (c - a) / 10 := by
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
    Real.volume_real_Ioo_of_le hac, smul_eq_mul]
  ring

lemma integrableOn_indicator_Iic (a c : ℝ) :
    IntegrableOn ((Iic c).indicator (fun _ => (1 / 10 : ℝ))) (Ioi a) := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic]
  exact integrableOn_const (ne_top_of_le_ne_top (b := volume (Ioc a c)) (by simp [Real.volume_Ioc])
    (measure_mono fun x hx => ⟨hx.2, hx.1⟩))

/-! ### The value law: tail bounds at `2` and at `u*` -/

/-- The left-continuous value CDF `F(x) = P[v < x]` of `TRI(3, 1/10)`. -/
noncomputable def F (x : ℝ) : ℝ := (triLaw θ₃).real (Iio x)

/-- `x (1 - F(x)) / F(x) = 1/3` for `0 < x ≤ 3`; Lemma 30 bounds the tail by this quantity. -/
lemma tailBound_eq {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) : x * ((1 - F x) / F x) = 1 / 3 := by
  rw [F, measureReal_def, triLaw_Iio_toReal θ₃ hx0, ite_eq_left (show x ≤ θ₃.v from hx3)]
  simp only [θ₃]
  field_simp
  ring

/-! ### Facts about `u* = R⁻¹(1/2)` -/

lemma log_four_thirds_gt : 1 / 4 < Real.log (4 / 3) := by
  have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  norm_num at h ⊢
  linarith

lemma R_two : R 2 = 2 * Real.log (4 / 3) := by
  rw [R, show (2 : ℝ) ^ 2 / (2 ^ 2 - 1) = 4 / 3 by norm_num]

lemma uStar_mem : 2 < Rinv (1 / 2) ∧ Rinv (1 / 2) < 3 := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hu := one_lt_Rinv h0
  have hR := R_Rinv h0
  constructor
  · by_contra h
    push Not at h
    have := strictAntiOn_R.antitoneOn hu (show (1 : ℝ) < 2 by norm_num) h
    rw [hR, R_two] at this
    linarith [log_four_thirds_gt]
  · by_contra h
    push Not at h
    have hle := MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.alaeiV_le hu
    rw [hR, le_div_iff₀ (by nlinarith)] at hle
    nlinarith

lemma log_four_thirds_le : Real.log (1 + 1 / 3) ≤ 1 / 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 3 by norm_num)
  linarith

/-! ### The objective before and after preprocessing -/

lemma objective_input : ∫ x in Ioi (1 : ℝ), (1 - ∏ i ∈ Finset.univ, Ds i x) = 1 / 5 := by
  simp_rw [prod_Ds]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 1 < x) => one_sub_D (by linarith)),
    integral_indicator_Iic (by norm_num)]
  norm_num

/-- The right-continuous representative gives the same objective. -/
example : ∫ x in Ioi (1 : ℝ), (1 - Dr x) = 1 / 5 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 1 < x) => one_sub_Dr (by linarith)),
    integral_indicator_Iio (by norm_num)]
  norm_num

lemma objective_preprocessed :
    ∫ x in Ioc 1 (Rinv (1 / 2)), (1 - ∏ i ∈ Finset.univ, Ds i ((1 + 1 / 2) * x)) = 1 / 10 := by
  simp_rw [prod_Ds]
  rw [setIntegral_congr_fun measurableSet_Ioc
    (fun x (hx : x ∈ Ioc 1 (Rinv (1 / 2))) => one_sub_D_dilate (by linarith [hx.1])),
    setIntegral_indicator measurableSet_Iic]
  have : Ioc 1 (Rinv (1 / 2)) ∩ Iic 2 = Ioc 1 2 := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans uStar_mem.1.le⟩, h2⟩
  rw [this, setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]
  norm_num

/-- **A nonzero loss.** The (P1) objective `2 + ∫₁^∞ G` is `2 + 1/5` before preprocessing and
`2 + 1/10` after, a loss of `1/10`. -/
theorem loss_eq : (2 + ∫ x in Ioi (1 : ℝ), (1 - ∏ i ∈ Finset.univ, Ds i x)) = 2 + 1 / 5 ∧
    (2 + ∫ x in Ioc 1 (Rinv (1 / 2)), (1 - ∏ i ∈ Finset.univ, Ds i ((1 + 1 / 2) * x))) =
      2 + 1 / 10 ∧
    (∫ x in Ioi (1 : ℝ), (1 - ∏ i ∈ Finset.univ, Ds i x)) -
      ∫ x in Ioc 1 (Rinv (1 / 2)), (1 - ∏ i ∈ Finset.univ, Ds i ((1 + 1 / 2) * x)) = 1 / 10 := by
  rw [objective_input, objective_preprocessed]
  norm_num

/-- **`preprocessing_loss_le` at this instance.** Every premise is discharged from the laws:
the tail bounds `aᵢ = bᵢ = x (1 - F(x)) / F(x)` at `x = 2` and `x = u*`, and their potentials
`ln(4/3) ≤ R(2)` and `ln(4/3) ≤ ε`. The loss `1/10` is at most `5ε = 5/2`. -/
example : (∫ x in Ioi (1 : ℝ), (1 - ∏ i ∈ Finset.univ, Ds i x)) -
    ∫ x in Ioc 1 (Rinv (1 / 2)), (1 - ∏ i ∈ Finset.univ, Ds i ((1 + 1 / 2) * x)) ≤
      5 * (1 / 2) := by
  have hint (a : ℝ) (ha : 0 ≤ a) :
      IntegrableOn (fun y => 1 - Ds 0 y) (Ioi a) := by
    refine (integrableOn_congr_fun (by
      intro y hy; exact one_sub_D (by simp only [mem_Ioi] at hy; linarith)) measurableSet_Ioi).2
      (integrableOn_indicator_Iic a 3)
  have htail (x : ℝ) (hx : 2 ≤ x) (hx3 : x ≤ 3) :
      ∫ y in Ioi x, (1 - Ds 0 y) ≤ x * ((1 - F x) / F x) := by
    rw [tailBound_eq (by linarith) hx3,
      show (fun y => 1 - Ds 0 y) = fun y => 1 - D y from rfl,
      setIntegral_congr_fun measurableSet_Ioi (fun y (hy : x < y) => one_sub_D (by linarith)),
      integral_indicator_Iic hx3]
    linarith
  have h2 : (2 : ℝ) * ((1 - F 2) / F 2) = 1 / 3 := tailBound_eq (by norm_num) (by norm_num)
  have hu : Rinv (1 / 2) * ((1 - F (Rinv (1 / 2))) / F (Rinv (1 / 2))) = 1 / 3 :=
    tailBound_eq (by linarith [uStar_mem.1]) uStar_mem.2.le
  refine preprocessing_loss_le Finset.univ (a := fun _ => 2 * ((1 - F 2) / F 2))
    (b := fun _ => Rinv (1 / 2) * ((1 - F (Rinv (1 / 2))) / F (Rinv (1 / 2))))
    (by norm_num) (by norm_num) (fun i _ y => D_mem y) (fun i _ => D_mono)
    (fun i _ => hint 2 (by norm_num)) (fun i _ => htail 2 le_rfl (by norm_num))
    (fun i _ => by rw [h2]; norm_num) ?_ (fun i _ => hint _ (by linarith [uStar_mem.1]))
    (fun i _ => htail _ uStar_mem.1.le uStar_mem.2.le) (fun i _ => by rw [hu]; norm_num) ?_
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [h2, R_two, show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 / 3 by norm_num)]
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [hu]
    exact log_four_thirds_le

/-! ### Lemma 14 is attained -/

lemma objective_zero : ∫ x in Ioi (0 : ℝ), (1 - D x) = 3 / 10 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) => one_sub_D (by linarith)),
    integral_indicator_Iic (by norm_num)]
  norm_num

lemma objective_dilated : ∫ x in Ioi (1 : ℝ), (1 - D ((1 + 1 / 2) * x)) = 1 / 10 := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun x (hx : 1 < x) => one_sub_D_dilate (by linarith)), integral_indicator_Iic (by norm_num)]
  norm_num

/-- **Equality in the dilation estimate used to prove Lemma 14.** For `G = 1 - D` and `ε =
1/2`, both sides equal `1/10`. -/
example : (∫ x in Ioi (1 : ℝ), (1 - D x)) - ∫ x in Ioi (1 : ℝ), (1 - D ((1 + 1 / 2) * x)) =
    1 / 2 / (1 + 1 / 2) * ∫ x in Ioi (0 : ℝ), (1 - D x) := by
  have h1 := objective_input
  simp_rw [prod_Ds] at h1
  rw [h1, objective_dilated, objective_zero]
  norm_num

/-- The theorem applies to this `G`. -/
example : (∫ x in Ioi (1 : ℝ), (1 - D x)) - ∫ x in Ioi (1 : ℝ), (1 - D ((1 + 1 / 2) * x)) ≤
    1 / 2 / (1 + 1 / 2) * ∫ x in Ioi (0 : ℝ), (1 - D x) := by
  refine integral_sub_integral_dilate_le (G := fun x => 1 - D x)
    (fun x _ y _ hxy => by have := D_mono hxy; simp only; linarith) ?_ (by norm_num)
  refine (integrableOn_congr_fun (by
    intro y hy; exact one_sub_D (by simp only [mem_Ioi] at hy; linarith)) measurableSet_Ioi).2
    (integrableOn_indicator_Iic 0 3)

/-- **Falsifier: a mistaken constant.** With `ε / 2` in place of `ε / (1 + ε)` the bound fails. -/
example : ¬ (∫ x in Ioi (1 : ℝ), (1 - D x)) - ∫ x in Ioi (1 : ℝ), (1 - D ((1 + 1 / 2) * x)) ≤
    1 / 2 / 2 * ∫ x in Ioi (0 : ℝ), (1 - D x) := by
  have h1 := objective_input
  simp_rw [prod_Ds] at h1
  rw [h1, objective_dilated, objective_zero]
  norm_num

/-! ### The abstract tail estimate can fail without `ε ≤ 1` -/

/-- An abstract function, not a virtual-value law, with `1 - D' = 1` exactly on `(0, e³ - 1)`. -/
noncomputable def D' (x : ℝ) : ℝ := if x ∈ Ioo 0 (Real.exp 3 - 1) then 0 else 1

lemma one_sub_D' (x : ℝ) :
    1 - D' x = (Ioo 0 (Real.exp 3 - 1)).indicator (fun _ => (1 : ℝ)) x := by
  unfold D'
  by_cases h : x ∈ Ioo 0 (Real.exp 3 - 1)
  · rw [ite_eq_left h, indicator_of_mem h]; norm_num
  · rw [ite_eq_right h, indicator_of_notMem h]; norm_num

lemma exp_three_gt : 7 < Real.exp 3 := by
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
  norm_num at h
  linarith

lemma integral_one_sub_D' : ∫ x in Ioi (0 : ℝ), (1 - D' x) = Real.exp 3 - 1 := by
  have hpos : 0 < Real.exp 3 - 1 := by linarith [exp_three_gt]
  simp_rw [one_sub_D']
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self,
    setIntegral_const, Real.volume_real_Ioo_of_le hpos.le, smul_eq_mul]
  ring

/-- **Counterexample to the abstract tail estimate without `ε ≤ 1`.** At `ε = 3` the
premises hold with `a = e³ - 1`
(`ln(1 + a) = 3`), but `∫₀^∞ (1 - D') = e³ - 1 > 6 = 2ε`. -/
example : Real.log (1 + (Real.exp 3 - 1)) ≤ 3 ∧
    ∫ x in Ioi (0 : ℝ), (1 - D' x) ≤ Real.exp 3 - 1 ∧
    ¬ ∫ x in Ioi (0 : ℝ), (1 - D' x) ≤ 2 * 3 := by
  refine ⟨by rw [add_sub_cancel, Real.log_exp], integral_one_sub_D'.le, ?_⟩
  rw [integral_one_sub_D']
  linarith [exp_three_gt]

end NearOptimalityTest

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.preprocessing_loss_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preprocessing_loss_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.integral_sub_integral_dilate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sub_integral_dilate_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.integral_tail_le_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_tail_le_two_mul
