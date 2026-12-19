/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Coding.BalancedProductOfChainComplexes

/-!
# Tests of the binary balanced product

Check the degree of a generator and its boundary, and the complex with both maps zero.
-/

open Cslib.CodingTheory MulOpposite TensorProduct
open scoped MonoidAlgebra

local notation "𝔽₂" => ZMod 2

variable (G : Type*) [Group G]
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module 𝔽₂ A] [Module 𝔽₂ B]
    [Module 𝔽₂[G]ᵐᵒᵖ A] [Module 𝔽₂[G] B]
    {X Y : Type*} (a : Module.Basis X 𝔽₂ A) (b : Module.Basis Y 𝔽₂ B)
    (p : X → ℤ) (q : Y → ℤ) (dA : Module.End 𝔽₂[G]ᵐᵒᵖ A) (dB : Module.End 𝔽₂[G] B)
    (hA : dA.comp dA = 0) (hB : dB.comp dB = 0)
    (hp : ∀ x x', a.repr (dA (a x)) x' ≠ 0 → p x' = p x - 1)
    (hq : ∀ y y', b.repr (dB (b y)) y' ≠ 0 → q y' = q y - 1)

example (x : X) (y : Y) :
    let c := balancedProductOfChainComplexes G a b p q dA dB hA hB hp hq
    let pair := Balanced.mk 𝔽₂ 𝔽₂[G] A B
    pair (dA (a x)) (b y) + pair (a x) (dB (b y)) ∈ c.val.1 (p x + q y - 1) := by
  intro c pair
  rw [← c.property.2.2]
  exact c.property.2.1 _ (Submodule.subset_span ⟨x, y, rfl, rfl⟩)

example :
    (balancedProductOfChainComplexes G a b p q 0 0 (by simp) (by simp)
      (by simp) (by simp)).val.2 = 0 := by
  apply Balanced.hom_ext (k := 𝔽₂) (R := 𝔽₂[G]) (M := A) (N := B)
  intro u v
  rw [(balancedProductOfChainComplexes G a b p q 0 0 (by simp) (by simp)
    (by simp) (by simp)).property.2.2]
  simp
