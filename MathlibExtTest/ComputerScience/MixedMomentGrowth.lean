/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.MixedMomentGrowth
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for mixed moment growth tails

Concrete instances and corollaries of `ProbabilityTheory.mixedMomentGrowth_tail_le`,
covering both `max` branches on non-degenerate numbers and both conjuncts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.ComputerScience.MixedMomentGrowth

/-- The `p₀`-dominates branch: with `δ = exp (-1)`, `log (exp 1 / δ) = 2 < 5`. -/
example : max (5:ℝ) (Real.log (Real.exp 1 / Real.exp (-1))) = 5 := by
  have hlog : Real.log (Real.exp 1 / Real.exp (-1)) = 2 := by
    have h : Real.exp 1 / Real.exp (-1) = Real.exp 2 := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [h, Real.log_exp]
  rw [hlog]
  norm_num

/-- The `log`-dominates branch: with `δ = exp (-3)`, `log (exp 1 / δ) = 4 > 2`. -/
example : max (2:ℝ) (Real.log (Real.exp 1 / Real.exp (-3))) = 4 := by
  have hlog : Real.log (Real.exp 1 / Real.exp (-3)) = 4 := by
    have h : Real.exp 1 / Real.exp (-3) = Real.exp 4 := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [h, Real.log_exp]
  rw [hlog]
  norm_num

/-- `exp (-1)` lies strictly inside `(0, 1)`. -/
example : (0:ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 1 := by
  constructor
  · exact Real.exp_pos _
  · rw [Real.exp_lt_one_iff]
    norm_num

/-- `exp (-3)` lies strictly inside `(0, 1)`. -/
example : (0:ℝ) < Real.exp (-3) ∧ Real.exp (-3) < 1 := by
  constructor
  · exact Real.exp_pos _
  · rw [Real.exp_lt_one_iff]
    norm_num

/-- Constant `1` satisfies the mixed moment bound with `a = b = 1`, `p₀ = 2`. -/
example (p : ℝ) (hp : 2 ≤ p) :
    eLpNorm (fun _ : Unit => (1:ℝ)) (ENNReal.ofReal p) (Measure.dirac ()) ≤
      ENNReal.ofReal (1 * p + 1 * Real.sqrt p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hp
  have h0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hμ : Measure.dirac () ≠ 0 := by simp
  have hLp : eLpNorm (fun _ : Unit => (1:ℝ)) (ENNReal.ofReal p) (Measure.dirac ())
      = ENNReal.ofReal 1 := by
    rw [eLpNorm_const _ h0 hμ]
    simp
  rw [hLp]
  have hp1 : (1:ℝ) ≤ p := le_trans (by norm_num) hp
  have hle : (1:ℝ) ≤ 1 * p + 1 * Real.sqrt p := by
    calc (1:ℝ) ≤ 1 * p := by simpa using hp1
      _ ≤ 1 * p + 1 * Real.sqrt p := le_add_of_nonneg_right (by positivity)
  exact ENNReal.ofReal_le_ofReal hle

/-- With `a = b = 0` the same constant violates the bound, so the hypotheses matter. -/
example : ¬ ∀ p : ℝ, 2 ≤ p →
    eLpNorm (fun _ : Unit => (1:ℝ)) (ENNReal.ofReal p) (Measure.dirac ()) ≤
      ENNReal.ofReal (0 * p + 0 * Real.sqrt p) := by
  intro h
  have h2 := h 2 le_rfl
  have hp_pos : (0:ℝ) < 2 := by norm_num
  have h0 : ENNReal.ofReal (2:ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hμ : Measure.dirac () ≠ 0 := by simp
  have hLp : eLpNorm (fun _ : Unit => (1:ℝ)) (ENNReal.ofReal 2) (Measure.dirac ())
      = ENNReal.ofReal 1 := by
    rw [eLpNorm_const _ h0 hμ]
    simp
  rw [hLp] at h2
  simp at h2

/-- The theorem applies to constant `1` with `a = b = 1`, `p₀ = 2`, `δ = exp (-3)`. -/
example :
    let pδ := max (2:ℝ) (Real.log (Real.exp 1 / Real.exp (-3)))
    let t := Real.exp 1 * (1 * pδ + 1 * Real.sqrt pδ)
    (Measure.dirac ()).real {_ω : Unit | t < |(1:ℝ)|} ≤ Real.exp (-3) ∧
      1 - Real.exp (-3) ≤ (Measure.dirac ()).real {_ω : Unit | |(1:ℝ)| ≤ t} := by
  have hY : AEStronglyMeasurable (fun _ : Unit => (1:ℝ)) (Measure.dirac ()) :=
    aestronglyMeasurable_const
  have ha : (0:ℝ) ≤ 1 := by norm_num
  have hb : (0:ℝ) ≤ 1 := by norm_num
  have hp₀ : (1:ℝ) ≤ 2 := by norm_num
  have hmoment : ∀ p : ℝ, 2 ≤ p →
      eLpNorm (fun _ : Unit => (1:ℝ)) (ENNReal.ofReal p) (Measure.dirac ()) ≤
        ENNReal.ofReal (1 * p + 1 * Real.sqrt p) := by
    intro p hp
    have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hp
    have h0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
    have hμ : Measure.dirac () ≠ 0 := by simp
    have hLp : eLpNorm (fun _ : Unit => (1:ℝ)) (ENNReal.ofReal p) (Measure.dirac ())
        = ENNReal.ofReal 1 := by
      rw [eLpNorm_const _ h0 hμ]
      simp
    rw [hLp]
    have hp1 : (1:ℝ) ≤ p := le_trans (by norm_num) hp
    have hle : (1:ℝ) ≤ 1 * p + 1 * Real.sqrt p := by
      calc (1:ℝ) ≤ 1 * p := by simpa using hp1
        _ ≤ 1 * p + 1 * Real.sqrt p := le_add_of_nonneg_right (by positivity)
    exact ENNReal.ofReal_le_ofReal hle
  have hδ_pos : (0:ℝ) < Real.exp (-3) := Real.exp_pos _
  have hδ_lt_one : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact mixedMomentGrowth_tail_le (Measure.dirac ()) (fun _ => 1) hY 1 1 2 ha hb hp₀ hmoment
    (Real.exp (-3)) hδ_pos hδ_lt_one

/-- Left conjunct with `p₀` dominating: `a = 2`, `b = 3`, `p₀ = 5`, `δ = exp (-1)`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (hY : AEStronglyMeasurable Y μ)
    (hmoment : ∀ p : ℝ, 5 ≤ p →
      eLpNorm Y (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2 * p + 3 * Real.sqrt p)) :
    let pδ := max (5:ℝ) (Real.log (Real.exp 1 / Real.exp (-1)))
    let t := Real.exp 1 * (2 * pδ + 3 * Real.sqrt pδ)
    μ.real {ω | t < |Y ω|} ≤ Real.exp (-1) := by
  intro pδ t
  have ha : (0:ℝ) ≤ 2 := by norm_num
  have hb : (0:ℝ) ≤ 3 := by norm_num
  have hp₀ : (1:ℝ) ≤ 5 := by norm_num
  have hδ_pos : (0:ℝ) < Real.exp (-1) := Real.exp_pos _
  have hδ_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact (mixedMomentGrowth_tail_le μ Y hY 2 3 5 ha hb hp₀ hmoment (Real.exp (-1)) hδ_pos
    hδ_lt_one).left

/-- Right conjunct with `p₀` dominating, same numbers. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (hY : AEStronglyMeasurable Y μ)
    (hmoment : ∀ p : ℝ, 5 ≤ p →
      eLpNorm Y (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2 * p + 3 * Real.sqrt p)) :
    let pδ := max (5:ℝ) (Real.log (Real.exp 1 / Real.exp (-1)))
    let t := Real.exp 1 * (2 * pδ + 3 * Real.sqrt pδ)
    1 - Real.exp (-1) ≤ μ.real {ω | |Y ω| ≤ t} := by
  intro pδ t
  have ha : (0:ℝ) ≤ 2 := by norm_num
  have hb : (0:ℝ) ≤ 3 := by norm_num
  have hp₀ : (1:ℝ) ≤ 5 := by norm_num
  have hδ_pos : (0:ℝ) < Real.exp (-1) := Real.exp_pos _
  have hδ_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact (mixedMomentGrowth_tail_le μ Y hY 2 3 5 ha hb hp₀ hmoment (Real.exp (-1)) hδ_pos
    hδ_lt_one).right

/-- Left conjunct with `log` dominating: `a = 1`, `b = 2`, `p₀ = 2`, `δ = exp (-3)`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (hY : AEStronglyMeasurable Y μ)
    (hmoment : ∀ p : ℝ, 2 ≤ p →
      eLpNorm Y (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (1 * p + 2 * Real.sqrt p)) :
    let pδ := max (2:ℝ) (Real.log (Real.exp 1 / Real.exp (-3)))
    let t := Real.exp 1 * (1 * pδ + 2 * Real.sqrt pδ)
    μ.real {ω | t < |Y ω|} ≤ Real.exp (-3) := by
  intro pδ t
  have ha : (0:ℝ) ≤ 1 := by norm_num
  have hb : (0:ℝ) ≤ 2 := by norm_num
  have hp₀ : (1:ℝ) ≤ 2 := by norm_num
  have hδ_pos : (0:ℝ) < Real.exp (-3) := Real.exp_pos _
  have hδ_lt_one : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact (mixedMomentGrowth_tail_le μ Y hY 1 2 2 ha hb hp₀ hmoment (Real.exp (-3)) hδ_pos
    hδ_lt_one).left

/-- Right conjunct with `log` dominating, same numbers. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (hY : AEStronglyMeasurable Y μ)
    (hmoment : ∀ p : ℝ, 2 ≤ p →
      eLpNorm Y (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (1 * p + 2 * Real.sqrt p)) :
    let pδ := max (2:ℝ) (Real.log (Real.exp 1 / Real.exp (-3)))
    let t := Real.exp 1 * (1 * pδ + 2 * Real.sqrt pδ)
    1 - Real.exp (-3) ≤ μ.real {ω | |Y ω| ≤ t} := by
  intro pδ t
  have ha : (0:ℝ) ≤ 1 := by norm_num
  have hb : (0:ℝ) ≤ 2 := by norm_num
  have hp₀ : (1:ℝ) ≤ 2 := by norm_num
  have hδ_pos : (0:ℝ) < Real.exp (-3) := Real.exp_pos _
  have hδ_lt_one : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact (mixedMomentGrowth_tail_le μ Y hY 1 2 2 ha hb hp₀ hmoment (Real.exp (-3)) hδ_pos
    hδ_lt_one).right

/-- Degenerate `M = 0` branch: constant `0` with `a = b = 0` still applies. -/
example :
    let pδ := max (5:ℝ) (Real.log (Real.exp 1 / Real.exp (-1)))
    let t := Real.exp 1 * (0 * pδ + 0 * Real.sqrt pδ)
    (Measure.dirac ()).real {_ω : Unit | t < |(0:ℝ)|} ≤ Real.exp (-1) ∧
      1 - Real.exp (-1) ≤ (Measure.dirac ()).real {_ω : Unit | |(0:ℝ)| ≤ t} := by
  have hY : AEStronglyMeasurable (fun _ : Unit => (0:ℝ)) (Measure.dirac ()) :=
    aestronglyMeasurable_const
  have ha : (0:ℝ) ≤ 0 := le_rfl
  have hb : (0:ℝ) ≤ 0 := le_rfl
  have hp₀ : (1:ℝ) ≤ 5 := by norm_num
  have hmoment : ∀ p : ℝ, 5 ≤ p →
      eLpNorm (fun _ : Unit => (0:ℝ)) (ENNReal.ofReal p) (Measure.dirac ()) ≤
        ENNReal.ofReal (0 * p + 0 * Real.sqrt p) := by
    intro p _
    simp
  have hδ_pos : (0:ℝ) < Real.exp (-1) := Real.exp_pos _
  have hδ_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact mixedMomentGrowth_tail_le (Measure.dirac ()) (fun _ => 0) hY 0 0 5 ha hb hp₀ hmoment
    (Real.exp (-1)) hδ_pos hδ_lt_one

end MathlibExtTest.ComputerScience.MixedMomentGrowth

end
