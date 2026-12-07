/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.InstructionSet
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Matrix Matrix.Norms.L2Operator
open MathlibExt.QuantumInformation.Finite

namespace MathlibExtTest.QuantumInformation.Finite

private def negIdentity : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by simp), by simp [Matrix.det_neg]⟩⟩

private def quarterTurn : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]),
      by simp [Matrix.det_fin_two]⟩⟩

-- A quarter turn has inverse with upper-right entry `-1`, not `1`.
private theorem quarterTurn_inv_ne : quarterTurn⁻¹ ≠ quarterTurn := by
  intro h
  have h01 := congrArg (fun M : Matrix.specialUnitaryGroup (Fin 2) ℂ => M.val 0 1) h
  rw [← Matrix.star_eq_inv] at h01
  norm_num [quarterTurn, Matrix.specialUnitaryGroup.coe_star, Matrix.star_apply] at h01

example : ¬ IsInstructionSet ({quarterTurn} : Finset _) := by
  classical
  intro hG
  exact quarterTurn_inv_ne (Finset.mem_singleton.mp (hG.inv_mem (Finset.mem_singleton_self _)))

-- The inverse-closed alphabet `{I}` produces only `I`, even with an empty word.
private theorem prod_of_mem_identity (w : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hw : ∀ g ∈ w, g ∈ ({1} : Finset _)) : w.prod = 1 := by
  classical
  exact List.prod_eq_one fun g hg => Finset.mem_singleton.mp (hw g hg)

private theorem norm_two_identity : ‖(2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 2 := by
  rw [norm_smul, norm_one]
  norm_num

-- `-I - I = -2I`, of norm exactly `2`. Allowing a global phase would erase this gap.
example : ¬ IsInstructionSet ({1} : Finset (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
  classical
  intro hG
  obtain ⟨w, hw, hε⟩ := hG.exists_word negIdentity (by norm_num : (0 : ℝ) < 2)
  rw [prod_of_mem_identity w hw] at hε
  have hdiff : ((negIdentity : Matrix (Fin 2) (Fin 2) ℂ) - 1) = -(2 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [negIdentity, Matrix.one_apply, Matrix.smul_apply]
  change ‖(negIdentity : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2 at hε
  rw [hdiff, neg_smul, norm_neg, norm_two_identity] at hε
  exact (lt_irrefl _) hε

-- For `A = J - I`, where `J` is the quarter turn, `A†A = 2I`.
-- Thus the operator norm is greater than `1`, though every entry has norm `1`.
example : 1 < ‖(quarterTurn : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := (quarterTurn : Matrix (Fin 2) (Fin 2) ℂ) - 1
  have hA : star A * A = (2 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, quarterTurn, Matrix.mul_apply, Matrix.star_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, Fin.sum_univ_two]
  have hsq : ‖A‖ * ‖A‖ = 2 := by rw [← CStarRing.norm_star_mul_self, hA, norm_two_identity]
  change 1 < ‖A‖
  by_contra! h
  have hb := mul_le_mul h h (norm_nonneg A) zero_le_one
  rw [hsq, one_mul] at hb
  norm_num at hb

-- The definition excludes both dimensions below the page's lower bound.
example (G : Finset (Matrix.specialUnitaryGroup (Fin 0) ℂ)) : ¬ IsInstructionSet G :=
  fun hG => (by decide : ¬ 2 ≤ 0) hG.two_le

example (G : Finset (Matrix.specialUnitaryGroup (Fin 1) ℂ)) : ¬ IsInstructionSet G :=
  fun hG => (by decide : ¬ 2 ≤ 1) hG.two_le

-- Client: request an approximating word in a dimension that is not a power of two.
example {G : Finset (Matrix.specialUnitaryGroup (Fin 3) ℂ)} (hG : IsInstructionSet G)
    (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    ∃ w : List (Matrix.specialUnitaryGroup (Fin 3) ℂ),
      (∀ g ∈ w, g ∈ G) ∧ ‖(U : Matrix (Fin 3) (Fin 3) ℂ) - ↑w.prod‖ < 1 / 10 :=
  hG.exists_word U (by norm_num)

end MathlibExtTest.QuantumInformation.Finite
