/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EigenformCuspidalOrEisenstein

open MetaMathlibExt MetaMathlibExt.EisensteinBasis

-- An eigenform is a cusp form or has Eisenstein eigenvalues.
#check @EisensteinBasis.cuspForm_or_eisenstein

-- `heckeOp` at level `5`, weight `2`, trivial character and `p = 2`, at the index `1`: as `2 ∤ 1`,
-- only `c 2` remains.
example (c : ℕ → ℂ) : heckeOp 5 2 (1 : DirichletCharacter ℂ 5) 2 c 1 = c 2 := by
  norm_num [heckeOp]

-- The same operator at the index `2`: as `2 ∣ 2`, the second term `ε(2) 2^(2-1) c 1` is present.
example (c : ℕ → ℂ) : heckeOp 5 2 (1 : DirichletCharacter ℂ 5) 2 c 2 = c 4 + 2 * c 1 := by
  have hu : IsUnit ((2 : ℕ) : ZMod 5) := (ZMod.isUnit_iff_coprime 2 5).2 (by norm_num)
  simp only [heckeOp, LinearMap.coe_mk, AddHom.coe_mk, MulChar.one_apply hu]
  norm_num

-- Truncation kills the constant term, and `heckeOp` of a truncated sequence vanishes at `0`.
example (c : ℕ → ℂ) :
    trunc c 0 = 0 ∧ heckeOp 5 2 (1 : DirichletCharacter ℂ 5) 2 (trunc c) 0 = 0 :=
  ⟨by simp [trunc], heckeOp_trunc_zero c⟩
