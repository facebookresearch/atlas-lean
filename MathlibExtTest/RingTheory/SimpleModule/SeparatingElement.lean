/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.SeparatingElement

-- Two non-isomorphic simple modules are separated by an element of the algebra.
example {k A S S' : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup S] [Module A S]
    [Module k S] [IsScalarTower k A S] [FiniteDimensional k S] [IsSimpleModule A S]
    [AddCommGroup S'] [Module A S'] [Module k S'] [IsScalarTower k A S'] [FiniteDimensional k S']
    [IsSimpleModule A S'] (h : IsEmpty (S ≃ₗ[A] S')) :
    ∃ a : A, (∀ x : S, a • x = x) ∧ ∀ y : S', a • y = 0 :=
  IsSimpleModule.exists_smul_eq_self_and_smul_eq_zero k h

-- A module on which some element acts both as the identity and as `0` is zero: the case
-- `M' = M`, `P = ⊥`, `Q = ⊤`.
example {B M : Type*} [Ring B] [AddCommGroup M] [Module B M] (b : B) (hb : ∀ x : M, b • x = x)
    (hb' : ∀ y : M, b • y = 0) :
    Subsingleton (↥(⊤ : Submodule B M) ⧸ (⊥ : Submodule B M).comap (⊤ : Submodule B M).subtype) :=
  Submodule.subsingleton_of_linearEquiv_of_smul_eq_self_of_smul_eq_zero b hb hb'
    (LinearEquiv.refl B _)
