/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CuspConstantTermBottomRow

open CongruenceSubgroup ModularForm
open scoped MatrixGroups

-- The constant terms as a linear function of the form, on bottom rows modulo `N`.
#check @ModularForm.cuspConstFun

-- At the bottom row of `σ` it is the constant term at `σ ∞`; at the identity, that of `f`.
example {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k) :
    cuspConstFun f (0, 1) = cuspConstTerm f 1 := by
  simpa using cuspConstFun_bottomRow f 1

-- For `f` of type `(k, ε)`: the value at `(-c, -d)` is `ε(-1)` times the value at `(c, d)`.
example {N : ℕ} [NeZero N] {k : ℤ} {ε : DirichletCharacter ℂ N} {f : ModularForm (Gamma1 N) k}
    (hf : HasNebentypus ε f) (v : ZMod N × ZMod N) :
    cuspConstFun f (-v) = ε (-1) * cuspConstFun f v := by
  simpa using cuspConstFun_unit_smul hf (-1) v

-- The value at `(c, d + c)` is the value at `(c, d)`.
example {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k) (v : ZMod N × ZMod N) :
    cuspConstFun f (v.1, v.2 + v.1) = cuspConstFun f v := by
  simpa using cuspConstFun_add_mul f v 1

example {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k) (h : cuspConstFun f = 0) :
    ∃ g : CuspForm (Gamma1 N) k, ⇑g = ⇑f :=
  exists_cuspForm_of_cuspConstFun_eq_zero f h

-- At a pair that is no bottom row the value is `0`: modulo `4`, `(2, 2)` is not the bottom row of
-- an element of `SL(2, ℤ)`, since its determinant would be even.
example {k : ℤ} (f : ModularForm (Gamma1 4) k) : cuspConstFun f (2, 2) = 0 := by
  refine cuspConstFun_of_not_exists f ?_
  rintro ⟨σ, hσ⟩
  simp only [Prod.mk.injEq] at hσ
  obtain ⟨hc, hd⟩ := hσ
  have hdet : (σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 : ℤ) = 1 := by
    rw [← Matrix.det_fin_two]
    exact σ.det_coe
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) hdet
  push_cast at h4
  rw [hc, hd] at h4
  generalize ((σ 0 0 : ℤ) : ZMod 4) = a at h4
  generalize ((σ 0 1 : ℤ) : ZMod 4) = b at h4
  revert a b
  decide
