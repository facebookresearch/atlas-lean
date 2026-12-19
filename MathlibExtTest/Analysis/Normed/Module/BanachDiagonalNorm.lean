/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Module.BanachDiagonalNorm
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Notation

namespace BanachDiagonalNormTest
open ContinuousMultilinearMap Finset
private abbrev Form := ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂ) ℝ

private noncomputable def negSquare : Form :=
  -(ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
    (fun _ ↦ Complex.reCLM)

-- A symmetric negative semidefinite form. Its maximal signed diagonal value is zero,
-- but the diagonal attains the absolute operator norm, which is positive.
example : (∀ x : ℂ, negSquare (fun _ ↦ x) ≤ 0) ∧
    ∃ x : ℂ, ‖x‖ = 1 ∧ |negSquare (fun _ ↦ x)| = ‖negSquare‖ ∧ 0 < ‖negSquare‖ := by
  have sym (m : Fin 2 → ℂ) (σ : Equiv.Perm (Fin 2)) : negSquare (m ∘ σ) = negSquare m := by
    simp only [negSquare, neg_apply, compContinuousLinearMap_apply, mkPiAlgebra_apply,
      Complex.reCLM_apply, Function.comp_apply]
    rw [Equiv.prod_comp σ (fun i ↦ (m i).re)]
  obtain ⟨x, hx, att⟩ := exists_unit_diagonal_eq_norm_of_symmetric (by decide : 0 < 2) negSquare sym
  refine ⟨fun x ↦ ?_, x, hx, att, ?_⟩
  · simpa [negSquare] using sq_nonneg x.re
  · apply norm_pos_iff.mpr; intro zero
    have eq := congrArg (fun f : Form ↦ f (fun _ ↦ (1 : ℂ))) zero
    norm_num [negSquare, Fin.prod_univ_two] at eq

private noncomputable def crossTerm (π : Fin 2 → (ℂ →L[ℝ] ℝ)) : Form :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap π

-- Without permutation symmetry a nonzero form can vanish on the entire diagonal.
example : ∃ T : Form, 0 < ‖T‖ ∧ ∀ x : ℂ, T (fun _ ↦ x) = 0 := by
  let T := crossTerm ![Complex.reCLM, Complex.imCLM] - crossTerm ![Complex.imCLM, Complex.reCLM]
  refine ⟨T, norm_pos_iff.mpr ?_, fun x ↦ ?_⟩
  · intro zero; have eq := congrArg (fun f : Form ↦ f ![1, Complex.I]) zero
    norm_num [T, crossTerm, Fin.prod_univ_two] at eq
  · simp [T, crossTerm, Fin.prod_univ_two, mul_comm]

end BanachDiagonalNormTest
