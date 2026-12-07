/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Adjunction.Mate

/-!
# Public neutral tricategory mate identities

`MateTests.lean` checks the two representative mate identities; these examples
cover the remaining seven results through an ordinary import, with
every square written out: the inverse right unitor case, both unitor source
cases as tensored atomic squares, and both unitor target cases, first as a
horizontal composite of left adjoint squares and then as the corresponding
horizontal composite of right adjoint squares.

No duality, opposite, or bridge declaration appears, and no mate is identified
with an externally selected paste.
-/

namespace CategoryTheory.Tricategory.Adjunction.MateImportIntegrity

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.TricategoryStruct CategoryTheory.TricategoryData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe x w v u

variable {B : Type u} [TricategoryData.{x, w, v, u} B] {a b c : B}

/-- `ρ` naturality is the inverse mate of `ρ•` naturality. -/
example {f f' : a ⟶ b} (u : f ⟶ f') :
    Bicategory.mateEquiv (adjRUnitInv f) (adjRUnitInv f') (rUnitInvNat u).hom
      = ((TricategoryData.rightUnitor (B := B) (a := a) (b := b)).hom.naturality u).inv :=
  mateEquiv_rUnitInvNat u

/-- The `λ` source square is the inverse mate, tensored on the right. -/
example {g g' : a ⟶ b} {f f' : b ⟶ c} (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    Bicategory.mateEquiv (lUnitSrcAdj g f) (lUnitSrcAdj g' f') (lUnitSrcNat u₁ u₂)
      = (squareTensorRight (B := B)
          ((TricategoryData.leftUnitor (B := B) (a := a) (b := b)).inv.naturality u₁) u₂).inv :=
  mateEquiv_lUnitSrcNat u₁ u₂

/-- The `ρ` source square is the inverse mate, tensored on the left. -/
example {g g' : a ⟶ b} {f f' : b ⟶ c} (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    Bicategory.mateEquiv (rUnitSrcAdj g f) (rUnitSrcAdj g' f') (rUnitSrcNat u₁ u₂)
      = (squareTensorLeft (B := B) u₁
          ((TricategoryData.rightUnitor (B := B) (a := b) (b := c)).hom.naturality u₂)).inv :=
  mateEquiv_rUnitSrcNat u₁ u₂

/-- `λ` target naturality splits into two atomic left adjoint squares. -/
example {g g' : a ⟶ b} {f f' : b ⟶ c} (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    lUnitTgtNat u₁ u₂
      = Bicategory.leftAdjointSquare.hcomp (assocNat (𝟙 (𝟙 a)) u₁ u₂).hom
          (lUnitNat (u₁ ⊗ₜ u₂)).hom :=
  lUnitTgtNat_eq_hcomp u₁ u₂

/-- `ρ` target naturality splits into two atomic left adjoint squares. -/
example {g g' : a ⟶ b} {f f' : b ⟶ c} (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    rUnitTgtNat u₁ u₂
      = Bicategory.leftAdjointSquare.hcomp (rUnitInvNat (u₁ ⊗ₜ u₂)).hom
          (assocNat u₁ u₂ (𝟙 (𝟙 c))).hom :=
  rUnitTgtNat_eq_hcomp u₁ u₂

/-- The `λ` target mate is the horizontal composite of the two atomic mates. -/
example {g g' : a ⟶ b} {f f' : b ⟶ c} (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    Bicategory.mateEquiv (lUnitTgtAdj g f) (lUnitTgtAdj g' f') (lUnitTgtNat u₁ u₂)
      = Bicategory.rightAdjointSquare.hcomp
          (Bicategory.mateEquiv (adjAssoc (𝟙 a) g f) (adjAssoc (𝟙 a) g' f')
            (assocNat (𝟙 (𝟙 a)) u₁ u₂).hom)
          (Bicategory.mateEquiv (adjLUnit (g ≫ f)) (adjLUnit (g' ≫ f'))
            (lUnitNat (u₁ ⊗ₜ u₂)).hom) :=
  mateEquiv_lUnitTgtNat u₁ u₂

/-- The `ρ` target mate is the horizontal composite of the two atomic mates. -/
example {g g' : a ⟶ b} {f f' : b ⟶ c} (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    Bicategory.mateEquiv (rUnitTgtAdj g f) (rUnitTgtAdj g' f') (rUnitTgtNat u₁ u₂)
      = Bicategory.rightAdjointSquare.hcomp
          (Bicategory.mateEquiv (adjRUnitInv (g ≫ f)) (adjRUnitInv (g' ≫ f'))
            (rUnitInvNat (u₁ ⊗ₜ u₂)).hom)
          (Bicategory.mateEquiv (adjAssoc g f (𝟙 c)) (adjAssoc g' f' (𝟙 c))
            (assocNat u₁ u₂ (𝟙 (𝟙 c))).hom) :=
  mateEquiv_rUnitTgtNat u₁ u₂

end CategoryTheory.Tricategory.Adjunction.MateImportIntegrity
