/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.NyquistArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ControlTheory.NyquistArc

open Polynomial

-- Use the identity factor at a nonzero centre, rather than a constant function.
example : ∃ δ > 0, ∀ r θ : ℝ, 0 < r → r < δ →
    ‖circleMap (2 : ℂ) r θ / 2 - 1‖ < (1 / 3 : ℝ) := by
  exact exists_uniform_relative_error_lt (g := id) (c := 2) continuousAt_id
    (by norm_num) (by norm_num)

example : ∃ δ > 0, ∀ r θ : ℝ, 0 < r → r < δ →
    let z := circleMap (2 : ℂ) r θ
    let e := z / 2 - 1
    ‖e‖ < (1 / 3 : ℝ) ∧ (z - 2)⁻¹ * z =
      2 * (r : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I)) * (1 + e) := by
  have h := exists_uniform_pole_factorization
    (f := fun z : ℂ => (z - 2)⁻¹ * z) (g := id) (c := 2) (k := 1) (ρ := 1) (η := 1 / 3)
    (by norm_num) continuousAt_id (by norm_num) (by norm_num) (by simp)
  simpa using h

example : 1 + rationalValue (C 3) X (2 : ℂ) = 5 / 2 := by
  have hz : aeval (2 : ℂ) (X : Polynomial ℝ) ≠ 0 := by norm_num
  rw [one_add_rationalValue_eq hz]
  norm_num

example : (2 : ℂ) ∈ indentedInterior {Complex.I} 3 1 := by
  simp only [indentedInterior, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  refine ⟨by simp, by norm_num, ?_⟩
  rw [dist_eq_norm]
  have h : (‖(2 : ℂ) - Complex.I‖ : ℝ) ^ 2 = 5 := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [norm_nonneg ((2 : ℂ) - Complex.I)]

-- An empty reversed interval cannot give a vacuous argument change for a zero function.
example : ¬ IsArgumentChange (fun _ => (0 : ℂ)) 1 0 7 := by
  intro h
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) h.1

-- A nonvanishing singleton has change zero, and cannot have a nonzero change.
example : IsArgumentChange (fun _ => (1 : ℂ)) 2 2 0 := by
  refine ⟨le_rfl, fun _ => 0, continuous_const.continuousOn, ?_, by simp⟩
  intro t ht
  simp

example : ¬ IsArgumentChange (fun _ => (1 : ℂ)) 2 2 1 := by
  rintro ⟨_, q, _, _, h⟩
  simp at h

end ControlTheory.NyquistArc
