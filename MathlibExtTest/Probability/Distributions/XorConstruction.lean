/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.XorConstruction
import Mathlib.Algebra.BigOperators.Fin

open MathlibExt.Probability.XorConstruction
open scoped BigOperators ENNReal

-- With one output coordinate there are no free bits, so the parity chooses the input law.
private theorem xorLaw_singleton (c : Bool) :
    xorLaw (PMF.pure false) (PMF.pure true) 0 c (fun _ ↦ c) = 1 := by
  classical
  have h (b : Fin 0 → Bool) : (selectorEquiv 0 c b).val 0 = c := by
    cases c <;> rfl
  rw [xorLaw_apply, ← (selectorEquiv 0 c).sum_comp]
  cases c <;> simp [h]

example : xorLaw (PMF.pure false) (PMF.pure true) 0 false (fun _ ↦ false) = 1 :=
  xorLaw_singleton false

example : xorLaw (PMF.pure false) (PMF.pure true) 0 true (fun _ ↦ true) = 1 :=
  xorLaw_singleton true

-- At arity three a specified even selector has mass 1/4, not 1/8.
example :
    ((PMF.uniformFintype (Fin 2 → Bool)).map (selectorEquiv 2 false))
      (selectorEquiv 2 false (fun _ ↦ true)) = (4 : ℝ≥0∞)⁻¹ := by
  rw [map_uniform_selectorEquiv, PMF.uniformFintype_apply, card_paritySelector]
  rfl

-- The two free bits can be nonzero; changing only the target parity flips the final bit.
example : (selectorEquiv 2 false (fun _ ↦ true)).val (Fin.last 2) = false := by decide
example : (selectorEquiv 2 true (fun _ ↦ true)).val (Fin.last 2) = true := by decide

-- The two maps have different laws, and one genuinely depends on its uniform seed.
example :
    (PMF.uniformFintype ((Fin 1 → Bool) × (Fin 2 → Bool))).map
      (xorSeed (fun _ ↦ false) id true) =
      xorLaw (PMF.pure false) (PMF.uniformFintype Bool) 1 true :=
  map_uniform_xorSeed _ _ _ _ (PMF.map_const _ _) (PMF.map_id _) 1 true

-- The first encoding can instead use a different finite seed type.
example :
    (PMF.uniformFintype ((Fin 1 → Bool) × (Fin 2 → Unit × Bool))).map
      (xorSeed (fun _ ↦ false) Prod.snd true) =
      xorLaw (PMF.pure false) (PMF.uniformFintype Bool) 1 true :=
  map_uniform_xorSeed_prod _ _ (fun _ ↦ false) id (PMF.map_const _ _) (PMF.map_id _) 1 true

example : xorSeed (fun _ : Bool ↦ false) id false
    ((fun _ : Fin 1 ↦ true), fun i : Fin 2 ↦ i = 1) 0 = false := by decide
example : xorSeed (fun _ : Bool ↦ false) id false
    ((fun _ : Fin 1 ↦ true), fun i : Fin 2 ↦ i = 1) 1 = true := by decide

-- At arity two and even parity, only the all-true selector can produce two true outputs.
-- Its mass is 1/2 and the two independent uniform draws contribute another factor 1/4.
example : xorLaw (PMF.pure false) (PMF.uniformFintype Bool) 1 false (fun _ ↦ true) =
    (8 : ℝ≥0∞)⁻¹ := by
  classical
  let bits : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun r ↦ r 0
      left_inv := fun _ ↦ rfl
      right_inv := fun r ↦ funext fun i ↦ congrArg r (Subsingleton.elim 0 i) }
  have hsel (b : Bool) (i : Fin 2) : (selectorEquiv 1 false (bits b)).val i = b := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · cases b <;> decide
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      cases b <;> decide
  have hm : (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) = (8 : ℝ≥0∞)⁻¹ := by
    have h₄ : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
      calc
        (4 : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞) * 2)⁻¹ := by norm_num
        _ = _ := ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by norm_num))
    calc
      _ = (2 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ := by rw [h₄]
      _ = ((2 : ℝ≥0∞) * 4)⁻¹ :=
        (ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by norm_num))).symm
      _ = _ := by norm_num
  rw [xorLaw_apply, ← (selectorEquiv 1 false).sum_comp, ← bits.sum_comp, Fintype.sum_bool]
  simpa [hsel, Fin.prod_univ_two, PMF.uniformFintype_apply, PMF.pure_apply, pow_two] using hm
