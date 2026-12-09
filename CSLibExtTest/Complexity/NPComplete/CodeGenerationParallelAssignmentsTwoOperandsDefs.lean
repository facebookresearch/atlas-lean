/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperandsDefs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperands

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignments
  (CodeGenerationParallelAssignmentsInstance CodeGenerationParallelAssignmentsFeasible)

example (i : CodeGenerationParallelAssignmentsInstance) :
    codeGenerationParallelAssignmentsTwoOperandsDec (bitEncode i) = true ↔
      WellFormed i ∧ CodeGenerationParallelAssignmentsFeasible i := by
  simp [codeGenerationParallelAssignmentsTwoOperandsDec, bitDecode_bitEncode]

/-- The assignments `v₀ ← op(v₁)`, `v₁ ← op(v₀)` with bound `1` need one saved variable. -/
private theorem swap_feasible :
    CodeGenerationParallelAssignmentsFeasible ((2, [[1], [0]], 1) :
      CodeGenerationParallelAssignmentsInstance) := by
  refine ⟨Equiv.refl _, ?_⟩
  simp

/-- With bound `1`, `v₀ ← op(v₁)`, `v₁ ← op(v₀)`, `v₂ ← op(v₃)`, `v₃ ← op(v₂)` is infeasible:
the variable of each swap that comes first is read later. -/
private theorem twoSwaps_infeasible :
    ¬ CodeGenerationParallelAssignmentsFeasible ((4, [[1], [0], [3], [2]], 1) :
      CodeGenerationParallelAssignmentsInstance) := by
  rintro ⟨π, hK⟩
  have saved : ∀ a b : Fin 4, [[1], [0], [3], [2]].getD b [] = [(a : ℕ)] →
      [[1], [0], [3], [2]].getD a [] = [(b : ℕ)] → a ≠ b → ∃ p, (π p = a ∨ π p = b) ∧ ∃ q, p < q ∧
        ((π p : ℕ) ∈ [[1], [0], [3], [2]].getD (π q) []) := by
    intro a b ha hb hab
    have hne : π.symm a ≠ π.symm b := fun h => hab (π.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨π.symm a, Or.inl (by simp), π.symm b, h, ?_⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ha]; simp
    · refine ⟨π.symm b, Or.inr (by simp), π.symm a, h, ?_⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hb]; simp
  obtain ⟨p, hp, hpS⟩ := saved 0 1 rfl rfl (by decide)
  obtain ⟨p', hp', hpS'⟩ := saved 2 3 rfl rfl (by decide)
  have hne : p ≠ p' := by
    rintro rfl
    rcases hp with h | h <;> rcases hp' with h' | h' <;> rw [h] at h' <;>
      exact absurd h' (by decide)
  have hsub : ({p, p'} : Set (Fin 4)) ⊆
      {p : Fin 4 | ∃ q, p < q ∧ ((π p : ℕ) ∈ [[1], [0], [3], [2]].getD (π q) [])} := by
    rintro x (rfl | rfl)
    · exact hpS
    · exact hpS'
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hne] at h2
  exact absurd (h2.trans hK) (by decide)

/-- The decision problem accepts the encoding of the swap. -/
example : codeGenerationParallelAssignmentsTwoOperandsDec
    (bitEncode ((2, [[1], [0]], 1) : CodeGenerationParallelAssignmentsInstance)) = true := by
  have hw : WellFormed ((2, [[1], [0]], 1) : CodeGenerationParallelAssignmentsInstance) := by
    unfold WellFormed CodeGenerationParallelAssignments.WellFormed; decide
  simp [codeGenerationParallelAssignmentsTwoOperandsDec, bitDecode_bitEncode, hw, swap_feasible]

/-- It rejects the encoding of the well-formed two-swap instance with bound `1`. -/
example : codeGenerationParallelAssignmentsTwoOperandsDec
    (bitEncode ((4, [[1], [0], [3], [2]], 1) : CodeGenerationParallelAssignmentsInstance)) =
      false := by
  simp [codeGenerationParallelAssignmentsTwoOperandsDec, bitDecode_bitEncode,
    twoSwaps_infeasible]

/-- An operand set of three variables is well formed for the parent problem but not here,
although the instance is feasible. -/
example : CodeGenerationParallelAssignments.WellFormed ((3, [[0, 1, 2], [], []], 1) :
      CodeGenerationParallelAssignmentsInstance) ∧
    CodeGenerationParallelAssignmentsFeasible ((3, [[0, 1, 2], [], []], 1) :
      CodeGenerationParallelAssignmentsInstance) ∧
    codeGenerationParallelAssignmentsTwoOperandsDec (bitEncode ((3, [[0, 1, 2], [], []], 1) :
      CodeGenerationParallelAssignmentsInstance)) = false := by
  have hw : ¬ WellFormed ((3, [[0, 1, 2], [], []], 1) :
      CodeGenerationParallelAssignmentsInstance) := by
    unfold WellFormed CodeGenerationParallelAssignments.WellFormed; decide
  refine ⟨by unfold CodeGenerationParallelAssignments.WellFormed; decide,
    ⟨Equiv.refl _, by
      simp only [Equiv.refl_apply]
      refine (Set.ncard_le_ncard (t := ∅) (fun p hp => ?_)).trans (by simp)
      obtain ⟨q, hq, hp⟩ := hp
      fin_cases q <;> fin_cases p <;> simp_all⟩, ?_⟩
  simp [codeGenerationParallelAssignmentsTwoOperandsDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : codeGenerationParallelAssignmentsTwoOperandsDec [true] = false := by
  have h : bitDecode (α := CodeGenerationParallelAssignmentsInstance) [true] = none := rfl
  simp [codeGenerationParallelAssignmentsTwoOperandsDec, h]

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperands
