/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.FluxConsistentSubnetwork
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for induced flux consistency -/

open Domains.Biology.SystemsBiology

noncomputable section

private def stoich : Matrix Unit (Fin 3) ℝ := fun _ => ![1, 1, 0]

private def signedMode : Fin 3 → ℝ := ![1, -1, 0]

-- The reversible second reaction carries negative flux. The inactive third one is discarded.
example : IsFluxConsistent (stoich.submatrix id (Subtype.val : {j : Fin 3 // j ≠ 2} → Fin 3))
    (Subtype.val ⁻¹' ({0} : Set (Fin 3))) (fun _ => -1) (fun _ => 1) := by
  let V : Set (Fin 3 → ℝ) := {signedMode}
  have hv : signedMode ∈ boundedFluxModes stoich {0} (fun _ => -1) (fun _ => 1) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · funext m
      norm_num [stoich, signedMode, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · intro i hi
      have hi' : i = 0 := hi
      rw [hi']
      norm_num [signedMode]
    · intro j
      fin_cases j <;> norm_num [signedMode]
    · intro j
      fin_cases j <;> norm_num [signedMode]
  apply isFluxConsistent_of_eq_biUnion_support (V := V) (A := {j : Fin 3 | j ≠ 2})
    (S := stoich) (l := fun _ => -1) (u := fun _ => 1) (I := {0})
  · exact Set.singleton_subset_iff.mpr hv
  · ext j
    fin_cases j <;> norm_num [V, Function.mem_support, signedMode]

-- A reaction pinned to zero by both bounds is blocked even when mass balance is automatic.
example : ¬ IsFluxConsistent (0 : Matrix Unit Unit ℝ) ∅ 0 0 := by
  intro h
  obtain ⟨v, hv, hn⟩ := h ()
  exact hn (le_antisymm (hv.2.2 ()) (hv.2.1 ()))

-- An empty family gives a consistent empty subnetwork, even with contradictory ambient bounds.
example (S : Matrix Unit Unit ℝ) :
    IsFluxConsistent (S.submatrix id (Subtype.val : (∅ : Set Unit) → Unit)) ∅
      (fun _ => 1) (fun _ => 0) := by
  apply isFluxConsistent_of_eq_biUnion_support (S := S) (I := ∅) (V := ∅)
    (l := fun _ => 1) (u := fun _ => 0) (A := ∅)
  · exact Set.empty_subset _
  · simp
