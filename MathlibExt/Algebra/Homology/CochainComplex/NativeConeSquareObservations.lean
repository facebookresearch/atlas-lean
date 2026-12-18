/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSquareHomology

/-!
# Actual zero-first observations of native cone squares

An actual map out of the target of a cochain comparison which kills that
comparison defines the native cone descent with first cochain zero. Strict
source-square maps retain this observation. Its native homology readout can
detect nonzero classes without assuming a kernel or quotient model.

The native cone descent is reused. Only the original annihilation equation
is input; no desired observation, exactness or comparison isomorphism is.

Source: derived here from native inclusion/descent characteristics.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.NativeConeSquare

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {I J I' J' L L' : CochainComplex C ℤ}

/-- **A strict source square retains an actual zero-first cone observation.**

Supply an actual square `φ;b = a;ψ`, an actual `β : J' → L` and its original
equation `ψ;β = 0`. The native cone map followed by `desc(ψ,0,β)` is the
native `desc(φ,0,b;β)`. This is an equality of actual cochain maps and uses
the original source square to prove the new annihilation equation.

Source: native cone inclusions and zero-first descent. -/
@[reassoc]
theorem square_observation (φ : I ⟶ J) (ψ : I' ⟶ J')
    (a : I ⟶ I') (b : J ⟶ J') (h : φ ≫ b = a ≫ ψ)
    (β : J' ⟶ L) (hβ : ψ ≫ β = 0) :
    mappingCone.map φ ψ a b h ≫ mappingCone.desc ψ 0 β (by simp [hβ]) =
      mappingCone.desc φ 0 (b ≫ β)
        (by
          have hz : φ ≫ (b ≫ β) = 0 := by
            rw [← Category.assoc, h, Category.assoc, hβ, comp_zero]
          simp [hz]) := by
  ext q
  apply (mappingCone.ext_from_iff (φ := φ) (q + 1) q rfl _ _).2
  constructor
  · simp [Category.assoc, inl_square_assoc]
  · simp [Category.assoc, inr_square_assoc]

/-- **Postcomposition retains the actual zero-first cone descent.**

For an actual annihilating `β : J → L` and arbitrary `γ : L → L'`, the
native observation followed by `γ` is the original native observation of
`β;γ`. No preservation or invertibility of the observation is input.

Source: the two native inclusion/descent equations. -/
@[reassoc]
theorem observation_postcompose (φ : I ⟶ J) (β : J ⟶ L)
    (hβ : φ ≫ β = 0) (γ : L ⟶ L') :
    mappingCone.desc φ 0 β (by simp [hβ]) ≫ γ =
      mappingCone.desc φ 0 (β ≫ γ)
        (by
          have hz : φ ≫ (β ≫ γ) = 0 := by
            rw [← Category.assoc, hβ, zero_comp]
          simp [hz]) := by
  ext q
  apply (mappingCone.ext_from_iff (φ := φ) (q + 1) q rfl _ _).2
  constructor <;> simp [Category.assoc]

/-- **Actual annihilating observations add in the native cone descent.**

For actual `β,β' : J → L` killed by `φ`, the zero-first descent of their
sum is the sum of their original native descents. The result lives in the
preadditive complex category; no exact coefficient functor is assumed.

Source: native first and second inclusion readouts. -/
theorem observation_add (φ : I ⟶ J) (β β' : J ⟶ L)
    (hβ : φ ≫ β = 0) (hβ' : φ ≫ β' = 0) :
    mappingCone.desc φ 0 (β + β') (by simp [hβ, hβ', Preadditive.comp_add]) =
      mappingCone.desc φ 0 β (by simp [hβ]) +
        mappingCone.desc φ 0 β' (by simp [hβ']) := by
  ext q
  apply (mappingCone.ext_from_iff (φ := φ) (q + 1) q rfl _ _).2
  constructor <;> simp [Preadditive.comp_add]

/-- **Native homology reads the actual strict-square observation law.**

If `C` has native homology, apply `homologyMap` at any integer `n` to the
preceding actual source-square equation. The observation retains the native
maps themselves; no model for the cone's homology is supplied.

Source: native homology functoriality and actual zero-first observation. -/
@[reassoc]
theorem square_observation_homology [CategoryWithHomology C]
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) (β : J' ⟶ L) (hβ : ψ ≫ β = 0) (n : ℤ) :
    homologyMap (mappingCone.map φ ψ a b h) n ≫
        homologyMap (mappingCone.desc ψ 0 β (by simp [hβ])) n =
      homologyMap (mappingCone.desc φ 0 (b ≫ β)
        (by
          have hz : φ ≫ (b ≫ β) = 0 := by
            rw [← Category.assoc, h, Category.assoc, hβ, comp_zero]
          simp [hz])) n := by
  simpa only [homologyMap_comp] using congrArg (fun f => homologyMap f n)
    (square_observation φ ψ a b h β hβ)

end CochainComplex.NativeConeSquare
