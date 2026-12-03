/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinHecke

open MetaMathlibExt

-- The Eisenstein coefficients satisfy the Hecke recurrence.
#check @EisensteinHecke.isHeckeRec_eisCoeff

-- The order of the two characters: at weight `3`, with `ψ` trivial modulo `1` and `φ` the
-- principal character modulo `2`, `σ(2) = ψ(2) φ(1) + ψ(1) φ(2) 2² = 1 + 0 = 1`.
example : EisensteinHecke.eisCoeff 3 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 2) 2 =
    1 := by
  have h2 : (2 : ℕ).divisors = {1, 2} := by decide
  have h0 : (1 : DirichletCharacter ℂ 2) (2 : ZMod 2) = 0 := MulChar.map_nonunit _ (by decide)
  simp [EisensteinHecke.eisCoeff, h2, h0]

-- Interchanging the characters gives `ψ(2) φ(1) + ψ(1) φ(2) 2² = 0 + 4 = 4`.
example : EisensteinHecke.eisCoeff 3 (1 : DirichletCharacter ℂ 2) (1 : DirichletCharacter ℂ 1) 2 =
    4 := by
  have h2 : (2 : ℕ).divisors = {1, 2} := by decide
  have h0 : (1 : DirichletCharacter ℂ 2) (2 : ZMod 2) = 0 := MulChar.map_nonunit _ (by decide)
  simp [EisensteinHecke.eisCoeff, h2, h0]
  norm_num

-- The convolution `eisFun` takes the same value.
example : EisensteinHecke.eisFun 3 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 2) 2 =
    1 := by
  have h2 : (2 : ℕ).divisors = {1, 2} := by decide
  have h0 : (1 : DirichletCharacter ℂ 2) (2 : ZMod 2) = 0 := MulChar.map_nonunit _ (by decide)
  simp [EisensteinHecke.eisFun_apply, EisensteinHecke.eisCoeff, h2, h0]

-- `eisCoeff` vanishes at `0`.
example (k : ℕ) (ψ : DirichletCharacter ℂ 1) (φ : DirichletCharacter ℂ 2) :
    EisensteinHecke.eisCoeff k ψ φ 0 = 0 := by
  simp [EisensteinHecke.eisCoeff]
