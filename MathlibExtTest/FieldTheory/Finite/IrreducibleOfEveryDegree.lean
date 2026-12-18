/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Finite.IrreducibleOfEveryDegree

open Polynomial

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- There is a monic irreducible polynomial of degree `5` over `𝔽₂`. -/
example : ∃ f : (ZMod 2)[X], f.Monic ∧ Irreducible f ∧ f.natDegree = 5 :=
  (FiniteField.exists_monic_irreducible_and_dvd_and_separable (ZMod 2) (by norm_num)).1

/-- Over `𝔽₂`, `X ^ 8 - X` is separable. -/
example : (X ^ 8 - X : (ZMod 2)[X]).Separable := by
  have h := (FiniteField.exists_monic_irreducible_and_dvd_and_separable (ZMod 2)
    (n := 3) (by norm_num)).2.2.1
  rwa [Nat.card_zmod] at h
