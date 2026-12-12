/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.CosetRepairEquation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace CosetRepairTest
open Cslib.CodingTheory.CosetRepair Finset Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private lemma root : IsPrimitiveRoot (2 : F) 3 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  intro j hj hj'; interval_cases j <;> decide

-- On the nonidentity coset 3·{1,2,4}, the order is 3,6,5. The linear polynomial X+2
-- gives the values 5,1,0. A changed middle symbol fails the local test.
private def x (i : Fin 3) : F := node (r := 2) 3 2 i
private def clean : Fin 3 → F := ![5,1,0]
private def bad : Fin 3 → F := ![5,2,0]
example : (∃ f : F[X], f.degree < 2 ∧ ∀ i, f.eval (x i) = clean i) ∧
    ¬(∃ f : F[X], f.degree < 2 ∧ ∀ i, f.eval (x i) = bad i) := by
  exact ⟨(local_image_iff (r := 2) root (by decide : (3 : F) ≠ 0) clean).2 (by decide +kernel),
    fun h ↦ (by decide +kernel : (∑ i, x i * bad i) ≠ 0)
      ((local_image_iff (r := 2) root (by decide : (3 : F) ≠ 0) bad).1 h)⟩

-- The second symbol is determined from just the first and third (even when one is zero).
example : -(∑ i ∈ univ.erase (1 : Fin 3), x i * clean i) / x 1 = 1 := by decide +kernel

-- A single surviving symbol does not suffice when both others are unknown. Apply the sharpness
-- theorem to exhibit a nonzero-at-zero local word agreeing with the zero word at the third slot.
example : ∃ f : F[X], f.degree < 2 ∧ f.eval (x 0) ≠ 0 ∧ f.eval (x 2) = 0 := by
  obtain ⟨f,hd,hn,he⟩ := indispensable (r := 2) root (by decide : (3 : F) ≠ 0) 0 1 (by decide)
  exact ⟨f, hd, hn, he 2 (by decide) (by decide)⟩

end CosetRepairTest
