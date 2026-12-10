/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PermanentLineCorrection
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! # A permanent oracle that is wrong on the target -/

open MathlibExt.InformationTheory.PermanentLineCorrection Finset

namespace PermanentLineCorrectionTest

private abbrev F := ZMod 31
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
private abbrev M := Matrix (Fin 1) (Fin 1) F
private noncomputable def faulty (A : M) : F := if A = 0 then 1 else A.permanent

example : faulty 0 ≠ (0 : M).permanent := by simp [faulty]

-- There are 31 matrices, with the zero target the sole erroneous input. This checks the
-- recovery guarantee at that very input, not just at a uniformly sampled target.
example : 21 ≤ #{B : M | correct faulty 0 B = some 0} := by
  classical
  let e : M ≃ F :=
    { toFun Y := Y 0 0
      invFun u := fun _ _ ↦ u
      left_inv Y := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      right_inv _ := rfl }
  have hcard : Fintype.card M = 31 := (Fintype.card_congr e).trans (ZMod.card 31)
  have he : (univ.filter fun A : M ↦ faulty A ≠ A.permanent) = {0} := by
    ext A; by_cases h : A = 0 <;> simp [faulty,h]
  have h := correct_two_thirds faulty (by decide) (by norm_num [F, ZMod.card])
    (by rw [he, card_singleton, hcard]; decide) (0 : M)
  apply (show ∀ a : ℕ, 2*31 ≤ 3*a → 21 ≤ a by omega)
  simpa only [hcard, Matrix.permanent_zero] using h

end PermanentLineCorrectionTest
