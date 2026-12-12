/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.EquilibriousDeletion
import Mathlib.Data.Fintype.Pi

/-! # Detect balanced prefixes from paired deletions -/

open MetaMathlibExt

private def balancedSix : Finset (Fin 6 → Bool) := Finset.univ.filter fun v ↦
  IsEquilibriousWord ((List.ofFn v).map fun x ↦ if x then 0 else 1)

-- The answer is independent of the chosen tail. Enumerating all 64 possible prefixes
-- detects the 20 that cancel, even if the two types of letters are grouped into long runs.
open scoped Classical in
example (w : Stream' Bool) (hw : BothLettersInfinite w) :
    (Finset.univ.filter (fun v : Fin 6 → Bool ↦
      deletion^[3] (List.ofFn v ++ₛ w).get = w.get)).card = 20 := by
  have eqn : Finset.univ.filter (fun v : Fin 6 → Bool ↦
      deletion^[3] (List.ofFn v ++ₛ w).get = w.get) = balancedSix := by
    apply Finset.filter_congr
    intro v _; exact deletion_iterate_prepend_eq_iff (List.ofFn v) (by simp) w hw
  rw [eqn]; decide

-- One round need not remove neighboring letters. The first and last halves of this
-- prefix are monochromatic, yet three rounds restore every admissible continuation.
example : ∀ w, BothLettersInfinite w →
    deletion^[3] ([true, true, true, false, false, false] ++ₛ w) = w :=
  (isEquilibriousWord_iff_deletion_iterate_prepend _ rfl).mp (by decide)

-- Both letters occurring infinitely often is essential to the single-tail converse.
-- On a constant tail the totalized deletion also fixes an unbalanced two-letter prefix.
example :
    ¬ IsEquilibriousWord ([true, true].map fun x ↦ if x then 0 else 1) ∧
    deletion ([true, true] ++ₛ (fun _ ↦ true)) = (fun _ ↦ true) := by
  refine ⟨by decide, ?_⟩
  have h : ([true, true] ++ₛ (fun _ ↦ true)).get = (fun _ ↦ true) := by
    funext i; rcases i with _ | (_ | i) <;> rfl
  have hc (b : Bool) : deleteFirst (fun _ ↦ true) b = (fun _ ↦ true) := by
    funext i; simp only [deleteFirst_apply, ite_self]
  change deletion ([true, true] ++ₛ (fun _ ↦ true)).get = _
  rw [h, deletion_eq_deleteFirst, hc, hc]
