/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdviceReconstructionLists
import Mathlib.Tactic

namespace AdviceReconstructionTest
open Complexity.AdviceReconstruction Finset

-- Always return the first truth-table entry. The event {true} sees two different tables
-- with exactly the same maximal advantage. Equality in the advantage cutoff excludes both.
private def toy (f : Bool → Bool) (_ : Unit) : Bool := f false

private def left : Bool → Bool := Bool.not
private def right : Bool → Bool := fun _ ↦ true

example : left ∈ distinguished toy 0 {true} ∧ right ∈ distinguished toy 0 {true} ∧
    left ∉ distinguished toy (1/2) {true} := by
  classical
  norm_num [distinguished,toy,left,right,Fintype.card_bool]

-- Two distinct tables cannot share advice even when the coins are plentiful and the advice
-- may be chosen separately for each test; two advice values suffice regardless of coin count.
private noncomputable def pair (_ : Finset Bool) : Finset (Bool → Bool) := {left,right}
private lemma sz (T : Finset Bool) : (pair T).card = 2 := by
  have h : left ≠ right := fun e ↦ by have := congrFun e true; simp [left,right] at this
  simp [pair,h]
example : ¬ Reconstructs pair 1 (Fin 100) ∧ Reconstructs pair 2 Unit := by
  rw [advice_iff,advice_iff]; simp [sz]

-- Without nonempty uniform coins the counting condition degenerates to zero ≤ zero.
example : Reconstructs pair 1 Empty := by
  refine ⟨fun _ _ _ _ ↦ false, fun _ _ _ ↦ ⟨0, fun _ ↦ ?_⟩⟩; simp

end AdviceReconstructionTest
