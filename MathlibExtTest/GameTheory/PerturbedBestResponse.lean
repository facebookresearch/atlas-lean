/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PerturbedBestResponse
import MathlibExt.Analysis.Calculus.DotProductGradient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for perturbed best response choice functions

Witnesses for `MathlibExt.GameTheory.PerturbedBestResponse`, with two strategies:

* `(1/2, 1/2)` lies in the open simplex and the vertex `(1, 0)` does not;
* the gradient along the simplex of the linear function `z ↦ (1, 3) ⬝ᵥ z` is `(-1, 1)`;
* the zero function is not an admissible perturbation (it is not strictly convex), while the
  entropy perturbation is one;
* the entropy perturbation is `-log 2` at `(1/2, 1/2)`, its choice at the payoff `(log 2, 0)` is
  `(2/3, 1/3)`, and the storage of the state `(1/2, 1/2)` at that payoff is
  `log 3 - (3/2) log 2 > 0`, while the storage of the choice itself is `0`.
-/

open MathlibExt.GameTheory.PerturbedBestResponse

namespace MathlibExtTest.GameTheory.PerturbedBestResponse

/-- The barycenter `(1/2, 1/2)` lies in the open simplex of two strategies. -/
example : ![(1 / 2 : ℝ), 1 / 2] ∈ simplexInterior (Fin 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]

/-- The vertex `(1, 0)` of the simplex is not in its relative interior. -/
example : ![(1 : ℝ), 0] ∉ simplexInterior (Fin 2) := fun h => by
  have := h.1 1
  norm_num at this

/-- The gradient along the simplex of the linear function `z ↦ (1, 3) ⬝ᵥ z` is `(-1, 1)` at every
point: its partial derivatives `(1, 3)` minus their mean `2`. -/
example (z : Fin 2 → ℝ) :
    simplexGradient (fun w : Fin 2 → ℝ => w ⬝ᵥ ![1, 3]) z = ![-1, 1] := by
  have h := (Real.hasFDerivAt_dotProduct ![(1 : ℝ), 3] z).fderiv
  funext i
  simp only [simplexGradient, h, Real.dotL_apply, Fin.sum_univ_two, Fintype.card_fin]
  fin_cases i <;> simp [dotProduct, Pi.single_apply] <;> norm_num

/-- The zero function is not an admissible perturbation: it is not strictly convex on the open
simplex. -/
example : ¬ IsAdmissiblePerturbation (fun _ : Fin 2 → ℝ => (0 : ℝ)) := by
  intro h
  have hx : ![(1 / 4 : ℝ), 3 / 4] ∈ simplexInterior (Fin 2) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have hy : ![(3 / 4 : ℝ), 1 / 4] ∈ simplexInterior (Fin 2) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have hne : ![(1 / 4 : ℝ), 3 / 4] ≠ ![(3 / 4 : ℝ), 1 / 4] := by
    intro he
    have := congrFun he 0
    norm_num at this
  have := h.strictConvexOn.2 hx hy hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp at this

/-- The entropy perturbation `z ↦ ∑ zᵢ log zᵢ` (with `μ = 1`) is admissible. -/
example : IsAdmissiblePerturbation (entropyPerturbation (ι := Fin 2) 1) :=
  isAdmissiblePerturbation_entropy one_pos

/-- The entropy perturbation with `μ = 1` is `-log 2` at `(1/2, 1/2)`. -/
example : entropyPerturbation 1 ![(1 / 2 : ℝ), 1 / 2] = -Real.log 2 := by
  simp only [entropyPerturbation, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, one_div, Real.log_inv]
  ring

-- The logit choice at the payoff `(log 2, 0)` is `(2/3, 1/3)`.
private theorem choice_log_two :
    choice (entropyPerturbation (ι := Fin 2) 1) ![Real.log 2, 0] = ![2 / 3, 1 / 3] := by
  rw [choice_entropy one_pos]
  funext i
  fin_cases i <;>
    norm_num [Real.softmax, Fin.sum_univ_two, Real.exp_log]

/-- The logit choice (entropy perturbation, `μ = 1`) at the payoff `(log 2, 0)` is `(2/3, 1/3)`,
the softmax of the payoff. -/
example : choice (entropyPerturbation (ι := Fin 2) 1) ![Real.log 2, 0] = ![2 / 3, 1 / 3] :=
  choice_log_two

/-- The storage of the state `(1/2, 1/2)` at the payoff `(log 2, 0)` under the entropy
perturbation is `log 3 - (3/2) log 2`, which is positive as the state is not the choice. -/
example : storage (entropyPerturbation 1) ![(1 / 2 : ℝ), 1 / 2] ![Real.log 2, 0] =
      Real.log 3 - 3 / 2 * Real.log 2 ∧
    0 < Real.log 3 - 3 / 2 * Real.log 2 := by
  refine ⟨?_, ?_⟩
  · rw [storage, choice_log_two]
    have h23 : Real.log (2 / 3) = Real.log 2 - Real.log 3 :=
      Real.log_div two_ne_zero three_ne_zero
    have h13 : Real.log (1 / 3) = -Real.log 3 := by
      rw [one_div, Real.log_inv]
    have h12 : Real.log (1 / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    simp only [entropyPerturbation, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, h23, h13, h12]
    ring
  · -- `3² = 9 > 8 = 2³`
    have h : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith

/-- The storage of the choice itself vanishes. -/
example : storage (entropyPerturbation 1) ![(2 / 3 : ℝ), 1 / 3] ![Real.log 2, 0] = 0 := by
  rw [storage, choice_log_two, sub_self]

end MathlibExtTest.GameTheory.PerturbedBestResponse
