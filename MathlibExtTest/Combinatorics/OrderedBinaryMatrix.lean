/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OrderedBinaryMatrix

/-! # Tests for ordered copies, binary edit counts, and the explicit removal pattern -/

namespace OrderedBinaryMatrix

private def cell (b : Bool) : Matrix (Fin 1) (Fin 1) Bool := Matrix.of fun _ _ ↦ b

private def offDiagonal : Matrix (Fin 2) (Fin 2) Bool := Matrix.of fun i j ↦ decide (i ≠ j)

private def constantMap (i : Fin 2) : Fin 1 → Fin 2 := fun _ ↦ i

private theorem strictMono_constantMap (i : Fin 2) : StrictMono (constantMap i) := by
  intro a b h
  rw [Subsingleton.elim b a] at h
  exact (lt_irrefl a h).elim

-- The row and column maps can select different indices.
example : (constantMap 0, constantMap 1) ∈ orderedCopies (cell true) offDiagonal :=
  mem_orderedCopies.mpr ⟨strictMono_constantMap 0, strictMono_constantMap 1,
    Matrix.ext fun _ _ ↦ rfl⟩

-- A copy must also match zeros, not just the support of the pattern.
example : (constantMap 0, constantMap 1) ∉ orderedCopies (cell false) offDiagonal := by
  intro h
  have he := (mem_orderedCopies.mp h).2.2
  have hbit := congrArg (fun M : Matrix (Fin 1) (Fin 1) Bool ↦ M 0 0) he
  change true = false at hbit
  cases hbit

private def zeros : Matrix (Fin 2) (Fin 2) Bool := Matrix.of fun _ _ ↦ false

private def swapTwo (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem not_strictMono_swapTwo : ¬ StrictMono swapTwo := by
  intro hm
  exact (show ¬ (1 : Fin 2) < 0 by decide) (hm (show (0 : Fin 2) < 1 by decide))

-- Both axes must preserve order, even on a constant matrix.
example : (swapTwo, id) ∉ orderedCopies zeros zeros :=
  fun h ↦ not_strictMono_swapTwo (mem_orderedCopies.mp h).1

example : (id, swapTwo) ∉ orderedCopies zeros zeros :=
  fun h ↦ not_strictMono_swapTwo (mem_orderedCopies.mp h).2.1

example : (id, id) ∈ orderedCopies zeros zeros :=
  mem_orderedCopies.mpr ⟨strictMono_id, strictMono_id, Matrix.ext fun _ _ ↦ rfl⟩

private theorem opposite_free (b : Bool) : CopyFree (cell b) (cell (!b)) := by
  apply copyFree_iff.mpr
  intro r c _ _ he
  have hbit := congrArg (fun M : Matrix (Fin 1) (Fin 1) Bool ↦ M 0 0) he
  change Bool.not b = b at hbit
  cases b <;> contradiction

-- Starting from the forbidden one-cell pattern costs exactly one edit in either direction.
example (b : Bool) : minEdits (by decide) (cell b) (cell b) = 1 := by
  apply le_antisymm
  · have hd := le_minEdits_iff.mp (le_refl (minEdits (by decide) (cell b) (cell b)))
      (cell (!b)) (opposite_free b)
    have hone : hammingDist (Function.uncurry (cell b)) (Function.uncurry (cell (!b))) = 1 := by
      cases b <;> decide
    exact hd.trans (le_of_eq hone)
  · apply le_minEdits_iff.mpr
    intro B hB
    apply Nat.succ_le_of_lt
    apply hammingDist_pos.mpr
    intro he
    have hB' : B = cell b := Matrix.ext fun i j ↦ (congrFun he (i, j)).symm
    subst B
    exact copyFree_iff.mp hB id id strictMono_id strictMono_id (Matrix.ext fun _ _ ↦ rfl)

-- Three anchor checks, at both ends of the five-bit block and on its exceptional diagonal.
example : removalPattern 31 31 = false ∧ removalPattern 31 32 = true := by decide
example : removalPattern 33 59 = false ∧ removalPattern 33 63 = true := by decide
example : removalPattern 48 59 = true ∧ removalPattern 48 63 = false := by decide
example : removalPattern 59 59 = true := by decide

-- Check the lower triangle and the two entry boundaries of the five-bit block.
example : removalPattern 1 0 = true ∧ removalPattern 32 31 = true ∧
    removalPattern 31 59 = true ∧ removalPattern 32 59 = false ∧
    removalPattern 32 58 = true := by decide

-- Attachments on each side, including zeros, and the entire terminal block.
example : removalPattern 0 64 = true ∧ removalPattern 1 65 = true ∧
    removalPattern 1 64 = false ∧ removalPattern 0 65 = false := by decide
example : removalPattern 64 0 = true ∧ removalPattern 65 1 = true ∧
    removalPattern 64 1 = false ∧ removalPattern 65 0 = false := by decide
example : removalPattern 64 64 = true ∧ removalPattern 64 65 = false ∧
    removalPattern 65 64 = true ∧ removalPattern 65 65 = true := by decide

end OrderedBinaryMatrix
