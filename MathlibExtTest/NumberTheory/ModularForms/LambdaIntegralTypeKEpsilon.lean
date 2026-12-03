/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.LambdaIntegralTypeKEpsilon

open MetaMathlibExt.DeligneSerre67

-- The zero form is `λ`-integral of every type.
example (O : Subring ℂ) (ε : DirichletCharacter ℂ 5) :
    (0 : ModularForm _ 1) ∈ lambdaIntegral O 5 1 ε :=
  (lambdaIntegral O 5 1 ε).zero_mem

-- `coeffMap` sends a `λ`-integral form to its first `q`-coefficients.
example (O : Subring ℂ) (ε : DirichletCharacter ℂ 5) (f : lambdaIntegral O 5 1 ε)
    (i : Fin (((1 : ℤ) * (CongruenceSubgroup.Gamma1 5).index).toNat / 12 + 1)) :
    (coeffMap O 5 1 ε f i : ℂ) =
      ModularFormClass.qCoeff (f : ModularForm (CongruenceSubgroup.Gamma1 5) 1) i :=
  rfl

-- The constant form `1` of weight `0` and level `1` is `λ`-integral of trivial type, and its image
-- under `coeffMap` at the index `0` is its constant coefficient `1`.
example (O : Subring ℂ) :
    ∃ h : (1 : ModularForm (CongruenceSubgroup.Gamma1 1) 0) ∈
        lambdaIntegral O 1 0 (1 : DirichletCharacter ℂ 1),
      (coeffMap O 1 0 1 ⟨1, h⟩ 0 : ℂ) = 1 := by
  have hq : ∀ n, ModularFormClass.qCoeff (1 : ModularForm (CongruenceSubgroup.Gamma1 1) 0) n =
      PowerSeries.coeff n (1 : PowerSeries ℂ) := fun n ↦ by
    simp [ModularFormClass.qCoeff, UpperHalfPlane.qExpansion_one]
  refine ⟨⟨fun γ _ τ ↦ ?_, fun n ↦ ?_⟩, ?_⟩
  · simp [Subsingleton.elim ((γ 1 1 : ℤ) : ZMod 1) 1]
  · rw [hq, PowerSeries.coeff_one]
    split_ifs
    · exact O.one_mem
    · exact O.zero_mem
  · change ModularFormClass.qCoeff (1 : ModularForm (CongruenceSubgroup.Gamma1 1) 0) 0 = 1
    rw [hq, PowerSeries.coeff_zero_one]

-- A `λ`-integral form killed by a nonzero scalar of `O` is zero: the module is torsion-free.
example (O : Subring ℂ) (ε : DirichletCharacter ℂ 5) (c : O) (f : lambdaIntegral O 5 1 ε)
    (h : c • f = 0) (hc : c ≠ 0) : f = 0 :=
  (smul_eq_zero.mp h).resolve_left hc
