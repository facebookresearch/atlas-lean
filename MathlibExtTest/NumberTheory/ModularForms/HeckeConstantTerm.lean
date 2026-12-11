/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.HeckeConstantTerm

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HeckeConstantTerm`. -/

open CongruenceSubgroup ModularForm

#check @cuspConstTerm_heckeTGamma1
#check @cuspConstFun_heckeTGamma1

-- Level `4`, `p = 3`: the constant term of `T_3 f` at `i∞` (bottom row `(0, 1)`).
example (ε : DirichletCharacter ℂ 4) (f : ModularForm (Gamma1 4) 2) (hf : HasNebentypus ε f) :
    cuspConstFun (heckeTGamma1 Nat.prime_three f) (0, 1) =
      cuspConstFun f (0, 1) + (3 : ℂ) ^ ((2 : ℤ) - 1) * cuspConstFun f (0, 3) := by
  have h := cuspConstFun_heckeTGamma1 Nat.prime_three (by decide) hf (0, 1)
  simpa using h

-- At a pair that is not a bottom row both sides vanish; at `(2, 2)` modulo `4`, for instance.
example : ¬ ∃ σ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    (((σ 1 0 : ℤ) : ZMod 4), ((σ 1 1 : ℤ) : ZMod 4)) = (2, 2) := by
  rw [exists_bottomRow_iff]
  rintro ⟨x, y, h⟩
  revert x y
  decide
