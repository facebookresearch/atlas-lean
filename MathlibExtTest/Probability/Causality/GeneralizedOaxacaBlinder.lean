/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder

/-!
# Tests for the generalized Oaxaca–Blinder imputation estimator

* The arms of a treated set are the set and its complement.
* An imputed outcome is observed in its own arm and predicted in the other.
* The estimator is the average effect of the imputed outcomes; with predictions that agree with
  the outcomes it is the average treatment effect.
* Mean-centered affine predictions with zero slopes are the intercepts.
* Allocation fractions on four units with one treated, and the error process of the zero function.
* The uniform assignment law is a probability measure.
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability.Causality
open MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder

namespace MathlibExtTest.Probability.Causality.GeneralizedOaxacaBlinder

local instance assignmentSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := ⊤

/-- Arm `1` is the treated set. -/
example (S : Finset (Fin 3)) : arm S 1 = S := by simp [arm]

/-- Arm `0` is the complement of the treated set. -/
example (S : Finset (Fin 3)) : arm S 0 = Sᶜ := by simp [arm]

/-- A treated unit keeps its observed treated outcome. -/
example (y : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → Fin 1 → ℝ) (μ : Fin 2 → (Fin 1 → ℝ) → ℝ) :
    imputedOutcome y x μ {0} 1 0 = y 1 0 := by
  simp [imputedOutcome, arm]

/-- A control unit's missing treated outcome is predicted. -/
example (y : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → Fin 1 → ℝ) (μ : Fin 2 → (Fin 1 → ℝ) → ℝ) :
    imputedOutcome y x μ {0} 1 1 = μ 1 (x 1) := by
  simp [imputedOutcome, arm]

/-- The estimator is the average effect of the imputed outcomes. -/
example {N k : ℕ} (y : Fin 2 → Fin N → ℝ) (x : Fin N → Fin k → ℝ)
    (μ : Fin 2 → (Fin k → ℝ) → ℝ) (S : Finset (Fin N)) :
    generalizedOaxacaBlinder y x μ S =
      ate (imputedOutcome y x μ S 0) (imputedOutcome y x μ S 1) := rfl

/-- On one unit, predicting each arm by that unit's outcome gives the average treatment
effect. -/
example (y : Fin 2 → Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ) (S : Finset (Fin 1)) :
    generalizedOaxacaBlinder y x (fun z _ => y z 0) S = ate (y 0) (y 1) := by
  have h : ∀ z (i : Fin 1), imputedOutcome y x (fun z _ => y z 0) S z i = y z i := by
    intro z i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [imputedOutcome]
  have h' : ∀ z, imputedOutcome y x (fun z _ => y z 0) S z = y z := fun z => funext (h z)
  rw [generalizedOaxacaBlinder, h' 0, h' 1]

/-- With zero slopes, mean-centered affine predictions are the intercepts. -/
example {N k : ℕ} (x : Fin N → Fin k → ℝ) (α : Fin 2 → ℝ) (z : Fin 2) (v : Fin k → ℝ) :
    centeredAffine x α 0 z v = α z := by
  simp [centeredAffine]

/-- On four units with one treated, the treated fraction is `1/4`. -/
example : allocation 4 1 1 = 1 / 4 := by norm_num [allocation]

/-- On four units with one treated, the control fraction is `3/4`. -/
example : allocation 4 1 0 = 3 / 4 := by norm_num [allocation, Fin.ext_iff]

/-- The error process of the zero function is zero. -/
example {N : ℕ} (n₁ : ℕ) (S : Finset (Fin N)) (z : Fin 2) :
    errorProcess n₁ S z (fun _ => 0) = 0 := by
  simp [errorProcess]

/-- The uniform assignment law on four units with one treated is a probability measure. -/
example : IsProbabilityMeasure (assignmentLaw 4 1) :=
  assignmentLaw_probability 4 1 (by norm_num)

end MathlibExtTest.Probability.Causality.GeneralizedOaxacaBlinder
