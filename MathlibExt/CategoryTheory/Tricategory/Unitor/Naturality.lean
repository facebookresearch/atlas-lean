/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.HComp
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Unitor source naturality isomorphism

The existing complete native μ source paste is packaged by its original
three-square Iso and hom readback. These bodies are relocated unchanged from
Duality.Op.Bridge.Mu.Data, which imports this owner and retains all identities.
Only native tricategory Data are required, with no μ modification or law.
-/

@[expose] public section

namespace CategoryTheory.TricategoryData

open Bicategory TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x w v u

variable {B : Type u} [TricategoryData.{x, w, v, u} B] {a b c : B}
  {f f' : a ⟶ b} {g g' : b ⟶ c}

private theorem unitSrcNat_eq_hcomp3_aux (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    unitSrcNat u₁ u₂
      = Bicategory.leftAdjointSquare.hcomp (squareTensorRight (rUnitInvNat u₁) u₂).hom
          (Bicategory.leftAdjointSquare.hcomp (assocNat u₁ (𝟙 (𝟙 b)) u₂).hom
            (squareTensorLeft u₁ (lUnitNat u₂)).hom) := by
  dsimp only [unitSrcNat, Bicategory.leftAdjointSquare.hcomp]
  bicategory

/-- The right-nested normalisation of `unitSrcNat`, matching the right-bracketing of
`unitSrc`. This is the form `Tᵒᵖ`'s side needs. -/
theorem unitSrcNat_eq_hcomp₃ (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    unitSrcNat u₁ u₂
      = Bicategory.leftAdjointSquare.hcomp (squareTensorRight (rUnitInvNat u₁) u₂).hom
          (Bicategory.leftAdjointSquare.hcomp (assocNat u₁ (𝟙 (𝟙 b)) u₂).hom
            (squareTensorLeft u₁ (lUnitNat u₂)).hom) :=
  unitSrcNat_eq_hcomp3_aux u₁ u₂

/-- `unitSrcNat` as an isomorphism (`μ`'s `Mσ`). -/
def unitSrcNatIso (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ≫ unitSrc f' g' ≅ unitSrc f g ≫ (u₁ ⊗ₜ u₂) :=
  Bicategory.hcompIso
    (Bicategory.hcompIso (squareTensorLeft u₁ (lUnitNat u₂)) (assocNat u₁ (𝟙 (𝟙 b)) u₂))
    (squareTensorRight (rUnitInvNat u₁) u₂)

theorem unitSrcNatIso_hom (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (unitSrcNatIso u₁ u₂).hom = unitSrcNat u₁ u₂ := by
  rw [unitSrcNatIso, Bicategory.hcompIso_hom, Bicategory.hcompIso_hom, ← unitSrcNat_eq_hcomp₃]

end CategoryTheory.TricategoryData
