/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Independence.IteratedIntegral
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Tests for expectation over an independent pair as an iterated integral

Two-point computation: for independent fair bits `X` and `Y`, the expected squared
difference is `1 / 2` through the iterated integral, while reusing `X` for `Y`
(ignoring independence) gives `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.Independence.IteratedIntegral

/-- Fair-bit measure: half mass on each of `0` and `1`. -/
noncomputable def fairBit : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure fairBit where
  measure_univ := by
    simp [fairBit, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Integral over the fair-bit measure is the average of the two values. -/
theorem integral_fairBit (f : Fin 2 → ℝ) : ∫ z, f z ∂fairBit = (f 0 + f 1) / 2 := by
  unfold fairBit
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Two-point check: independent fair bits differ with expected squared distance `1 / 2`,
while a bit never differs from itself. -/
example : (∫ ω : Fin 2 × Fin 2, ((((ω.1 : Fin 2) : ℝ) - ((ω.2 : Fin 2) : ℝ)) ^ 2)
      ∂(fairBit.prod fairBit)) = 1 / 2
    ∧ (∫ ω : Fin 2 × Fin 2, ((((ω.1 : Fin 2) : ℝ) - ((ω.1 : Fin 2) : ℝ)) ^ 2)
      ∂(fairBit.prod fairBit)) = 0 := by
  have h2bit : ∀ z : Fin 2, z = 0 ∨ z = 1 := by
    intro z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hF : Measurable (Function.uncurry
      (fun (a : Fin 2) (z : Fin 2) => ((a : ℝ) - (z : ℝ)) ^ 2)) :=
    measurable_of_finite _
  have hFb : ∀ a z : Fin 2, |((a : ℝ) - (z : ℝ)) ^ 2| ≤ (1 : ℝ) := by
    intro a z
    fin_cases a <;> fin_cases z <;> norm_num
  have hindep : IndepFun (Prod.fst : Fin 2 × Fin 2 → Fin 2) Prod.snd (fairBit.prod fairBit) :=
    indepFun_prod measurable_id measurable_id
  have hlaw : (fairBit.prod fairBit).map (Prod.snd : Fin 2 × Fin 2 → Fin 2) = fairBit := by
    rw [Measure.map_snd_prod]
    simp
  have hthm := integral_comp_eq_integral_integral_of_indepFun
    (X := (Prod.fst : Fin 2 × Fin 2 → Fin 2)) (Y := (Prod.snd : Fin 2 × Fin 2 → Fin 2))
    (F := fun (a : Fin 2) (z : Fin 2) => ((a : ℝ) - (z : ℝ)) ^ 2) (M := 1)
    measurable_fst measurable_snd hindep hlaw hF hFb
  have hindep_value : (∫ ω : Fin 2 × Fin 2, ((((ω.1 : Fin 2) : ℝ) - ((ω.2 : Fin 2) : ℝ)) ^ 2)
      ∂(fairBit.prod fairBit)) = 1 / 2 := by
    rw [hthm]
    have hinner : ∀ x : Fin 2 × Fin 2, (∫ z : Fin 2, ((((x.1 : Fin 2) : ℝ) - (z : ℝ)) ^ 2)
        ∂fairBit) = 1 / 2 := by
      intro x
      simp only [integral_fairBit]
      rcases h2bit x.1 with h0 | h0 <;> rw [h0] <;> norm_num
    simp only [hinner]
    rw [integral_const, probReal_univ, one_smul]
  have hdiag_value : (∫ ω : Fin 2 × Fin 2, ((((ω.1 : Fin 2) : ℝ) - ((ω.1 : Fin 2) : ℝ)) ^ 2)
      ∂(fairBit.prod fairBit)) = 0 := by
    have hfun : (fun ω : Fin 2 × Fin 2 => ((((ω.1 : Fin 2) : ℝ) - ((ω.1 : Fin 2) : ℝ)) ^ 2))
        = fun _ => (0 : ℝ) := by
      funext ω
      rw [sub_self]
      norm_num
    simp only [hfun]
    rw [integral_const, probReal_univ, one_smul]
  exact ⟨hindep_value, hdiag_value⟩

end MathlibExtTest.Probability.Independence.IteratedIntegral
