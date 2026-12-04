/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ScalarSellingRevenue
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic.NormNum

/-!
# Tests for one-buyer selling mechanisms and monopoly revenue

Two-point laws on `ℝ≥0`, their monopoly revenues, the scalar optimum over all measurable
mechanisms, and the zero-type normalization of a mechanism that subsidizes the buyer.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal
open MathlibExt.GameTheory.MechanismDesign

namespace MathlibExtTest.GameTheory.MechanismDesign.ScalarSellingRevenue

/-- The law with mass `w` at `a` and mass `v` at `b`. -/
noncomputable def twoPoint {α : Type*} [MeasurableSpace α]
    (a b : α) (w v : ℝ≥0) : Measure α :=
  (w : ℝ≥0∞) • Measure.dirac a + (v : ℝ≥0∞) • Measure.dirac b

theorem twoPoint_apply {α : Type*} [MeasurableSpace α]
    (a b : α) (w v : ℝ≥0) {s : Set α} (hs : MeasurableSet s) [Decidable (a ∈ s)]
    [Decidable (b ∈ s)] :
    twoPoint a b w v s = (if a ∈ s then (w : ℝ≥0∞) else 0) +
      (if b ∈ s then (v : ℝ≥0∞) else 0) := by
  simp only [twoPoint, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, indicator_apply, Pi.one_apply]
  split_ifs <;> simp

theorem twoPoint_probability {α : Type*} [MeasurableSpace α] (a b : α) {w v : ℝ≥0}
    (h : w + v = 1) : IsProbabilityMeasure (twoPoint a b w v) := by
  classical
  constructor
  rw [twoPoint_apply _ _ _ _ MeasurableSet.univ, ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _), ← ENNReal.coe_add, h, ENNReal.coe_one]

theorem lintegral_twoPoint {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : α) (w v : ℝ≥0) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂twoPoint a b w v) = (w : ℝ≥0∞) * f a + (v : ℝ≥0∞) * f b := by
  simp only [twoPoint, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]

/-- With two atoms `a < b`, the best price is one of them. -/
theorem twoPoint_monopoly {a b : ℝ≥0} (hab : a < b) (w v : ℝ≥0) :
    monopolyRevenue (twoPoint a b w v) =
      max ((a : ℝ≥0∞) * ((w : ℝ≥0∞) + (v : ℝ≥0∞))) ((b : ℝ≥0∞) * (v : ℝ≥0∞)) := by
  classical
  unfold monopolyRevenue
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [postedRevenue, twoPoint_apply _ _ _ _ measurableSet_Ici]
    simp only [mem_Ici]
    by_cases hta : t ≤ a
    · rw [ite_eq_left hta, ite_eq_left (hta.trans hab.le)]
      exact (by gcongr : (t : ℝ≥0∞) * (↑w + ↑v) ≤ (a : ℝ≥0∞) * (↑w + ↑v)).trans
        (le_max_left _ _)
    · rw [ite_eq_right hta, zero_add]
      by_cases htb : t ≤ b
      · rw [ite_eq_left htb]
        exact (by gcongr : (t : ℝ≥0∞) * ↑v ≤ (b : ℝ≥0∞) * ↑v).trans (le_max_right _ _)
      · simp [htb]
  · apply max_le
    · calc
        _ = postedRevenue (twoPoint a b w v) a := by
          simp [postedRevenue, twoPoint_apply _ _ _ _ measurableSet_Ici, hab.le]
        _ ≤ _ := le_iSup (postedRevenue (twoPoint a b w v)) a
    · calc
        _ = postedRevenue (twoPoint a b w v) b := by
          simp [postedRevenue, twoPoint_apply _ _ _ _ measurableSet_Ici, hab.not_ge]
        _ ≤ _ := le_iSup (postedRevenue (twoPoint a b w v)) b

/-- Fair law on the values `1` and `2`. -/
noncomputable def lawX : Measure ℝ≥0 := twoPoint 1 2 (1 / 2) (1 / 2)

/-- Law on the values `1` and `2` with weights `1/4` and `3/4`. -/
noncomputable def lawY : Measure ℝ≥0 := twoPoint 1 2 (1 / 4) (3 / 4)

instance : IsProbabilityMeasure lawX := twoPoint_probability _ _ (by norm_num)
instance : IsProbabilityMeasure lawY := twoPoint_probability _ _ (by norm_num)

theorem lawX_monopoly : monopolyRevenue lawX = 1 := by
  rw [lawX, twoPoint_monopoly (by norm_num : (1 : ℝ≥0) < 2)]
  norm_cast
  norm_num

theorem lawY_monopoly : monopolyRevenue lawY = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
  rw [lawY, twoPoint_monopoly (by norm_num : (1 : ℝ≥0) < 2), max_eq_right]
  · exact_mod_cast (show (2 : ℝ≥0) * (3 / 4) = 3 / 2 by norm_num)
  · have h : (1 : ℝ) * (1 / 4 + 3 / 4) ≤ 2 * (3 / 4) := by norm_num
    exact_mod_cast (show (1 : ℝ≥0) * (1 / 4 + 3 / 4) ≤ 2 * (3 / 4) by exact_mod_cast h)

/-- The price `2` earns `2 · 3/4` under `lawY`; the atom at the price buys. -/
example : (postedPrice 2).positiveRevenue lawY = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [postedPrice_positiveRevenue, postedRevenue, lawY, twoPoint_apply _ _ _ _ measurableSet_Ici]
  have h12 : ¬ (2 : ℝ≥0) ≤ 1 := by norm_num
  simp only [mem_Ici, h12, ite_false, le_refl, ite_true, zero_add]
  exact_mod_cast (show (2 : ℝ≥0) * (3 / 4) = 3 / 2 by norm_num)

/-- The scalar optimum over all measurable mechanisms is the monopoly revenue `3/2`. -/
example : MeasurableSellingMechanism.optimalRevenue scalarValue lawY = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
  rw [scalar_optimalRevenue_eq_monopolyRevenue, lawY_monopoly]

/-- The supremum of signed expected payments under `lawX` is `1`. -/
example :
    (⨆ M : MeasurableSellingMechanism scalarValue, M.expectedRevenue lawX) = (1 : ℝ≥0∞) := by
  rw [iSup_scalar_expectedRevenue_eq_monopolyRevenue, lawX_monopoly]

/-- A posted price at `t` that also pays the buyer `1` at every report. -/
noncomputable def subsidizedPrice (t : ℝ≥0) : MeasurableSellingMechanism scalarValue where
  alloc := (postedPrice t).alloc
  payment x := (postedPrice t).payment x - 1
  measurable_alloc := (postedPrice t).measurable_alloc
  measurable_payment := (postedPrice t).measurable_payment.sub measurable_const
  dsic x r := by linarith [(postedPrice t).dsic x r]
  ir x := by linarith [(postedPrice t).ir x]

private theorem scalarValue_nonneg' (x : ℝ≥0) (a : AllocationProbability) :
    0 ≤ scalarValue x a := mul_nonneg x.coe_nonneg a.2.1

/-- The subsidy makes the transfer at the zero report negative. -/
example : (subsidizedPrice 2).payment 0 = -1 := by
  norm_num [subsidizedPrice, postedPrice]

/-- Normalizing at the zero type removes the subsidy: the zero report becomes free. -/
example : ((subsidizedPrice 2).normalize 0 scalarValue_nonneg').payment 0 = 0 := by
  simp [MeasurableSellingMechanism.normalize]

/-- Normalization recovers the posted price at every report. -/
example (x : ℝ≥0) :
    ((subsidizedPrice 2).normalize 0 scalarValue_nonneg').payment x = (postedPrice 2).payment x := by
  norm_num [MeasurableSellingMechanism.normalize, subsidizedPrice, postedPrice]

/-- Under a probability law the negative part of the subsidized transfer is finite. -/
example :
    (∫⁻ x, ENNReal.ofReal (-(subsidizedPrice 2).payment x) ∂lawY) ≠ ∞ :=
  (subsidizedPrice 2).negativeRevenue_ne_top lawY 0 (fun a => by simp [scalarValue])

end MathlibExtTest.GameTheory.MechanismDesign.ScalarSellingRevenue
