/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleProfileAmplification
import Mathlib.Tactic.FinCases

/-!
# A private-pair product that beats ordinary concatenation

In the pentagon example of BPZ (§2, Example 1), squaring the profile $(2,1,2,0)$ produces
five independent words of length two, rather than four.
-/

namespace MathlibExtTest.Combinatorics.Coding.CycleProfileAmplification

open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
open MathlibExt.Combinatorics.Coding.CycleGraphCode

private def p : BPZProfile := ⟨2, 1, 2, 0⟩
private abbrev W := Fin 1 → ZMod 5
private def core (_ : Unit) : W := fun _ ↦ 2
private def port (b : Bool) (_ : Unit) : W := fun _ ↦ if b then 4 else 0
private def aux : Empty ⊕ Bool → W := Sum.elim Empty.elim (fun b _ ↦ if b then 3 else 1)

example : ∃ C : Finset (Fin 2 → ZMod 5), IsCycleCode 5 C ∧ C.card = 5 := by
  apply exists_cycleCode_of_profile_squaring (q := 5) (n := 1) p core port (fun _ ↦ false) aux id
    (k := 1)
  · intro i j _; exact Subsingleton.elim _ _
  · decide
  · intro _ i j _; exact Subsingleton.elim _ _
  · intro i j _; exact Subsingleton.elim _ _
  · exact (by decide : ∀ i j, CycleWordsClose (aux i) (aux j) → i = j) _ _
  · intro i; cases i
  · exact (by decide : ∀ i c j, CycleWordsClose (aux (.inr i)) (port c j) → id i = c) _ _ _
  · rfl
  · rfl
  · rfl
  · rfl

-- On the pentagon, cyclic wrap-around is confusable but a difference of two is not.
example : CycleWordsClose (fun _ : Fin 1 ↦ (0 : ZMod 5)) (fun _ ↦ 4) ∧
    ¬ CycleWordsClose (fun _ : Fin 1 ↦ (0 : ZMod 5)) (fun _ ↦ 2) := by decide

end MathlibExtTest.Combinatorics.Coding.CycleProfileAmplification
