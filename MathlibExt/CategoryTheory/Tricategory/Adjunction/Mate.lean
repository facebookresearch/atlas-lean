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

public import MathlibExt.CategoryTheory.Tricategory.Adjunction.Pasting
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.UnitSquare

/-!
# Mate identities for tricategory modifications

The nine neutral results needed before opposite, coop, and duality bridges.
Each states that the naturality square of the opposite tricategory is the
inverse mate of the original, or decomposes a composite target into atomic mates.

We reuse the bicategory-generic unit-square calculus from
`Bicategory.Pseudofunctor.Mates.UnitSquare` and the neutral pasting adjunctions
from `Tricategory.Adjunction.Pasting`. No `Op`, `Co`, `Coop`, duality, or bridge
imports appear here.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x w v u

namespace TricategoryData

variable {B : Type u} [TricategoryData.{x, w, v, u} B] {a b c d : B}

/-- `α•` naturality is the inverse mate of `α` naturality, under `α ⊣ α•`. -/
theorem mateEquiv_assocNat {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    Bicategory.mateEquiv (adjAssoc f g h) (adjAssoc f' g' h') (assocNat u₁ u₂ u₃).hom
      = ((associator (B := B) (a := a) (b := b) (c := c) (d := d)).inv.naturality
          (a := (f, g, h)) (b := (f', g', h')) (u₁, u₂, u₃)).inv :=
  Bicategory.Equivalence.appEquiv_mateEquiv
    (associator (B := B) (a := a) (b := b) (c := c) (d := d))
    (x := (f, g, h)) (y := (f', g', h')) (u₁, u₂, u₃)

/-- `λ•` naturality is the inverse mate of `λ` naturality, under `λ ⊣ λ•`. -/
theorem mateEquiv_lUnitNat {f f' : a ⟶ b} (u : f ⟶ f') :
    Bicategory.mateEquiv (adjLUnit f) (adjLUnit f') (lUnitNat u).hom
      = ((leftUnitor (B := B) (a := a) (b := b)).inv.naturality u).inv :=
  Bicategory.Equivalence.appEquiv_mateEquiv _ _

/-- `ρ` naturality is the inverse mate of `ρ•` naturality, under `ρ• ⊣ ρ`. -/
theorem mateEquiv_rUnitInvNat {f f' : a ⟶ b} (u : f ⟶ f') :
    Bicategory.mateEquiv (adjRUnitInv f) (adjRUnitInv f') (rUnitInvNat u).hom
      = ((rightUnitor (B := B) (a := a) (b := b)).hom.naturality u).inv :=
  Bicategory.Equivalence.appEquiv_mateEquiv _ _

/-- `λ` source cell: opposite square is inverse mate. -/
theorem mateEquiv_lUnitSrcNat {g g' : a ⟶ b} {f f' : b ⟶ c}
    (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    Bicategory.mateEquiv (lUnitSrcAdj g f) (lUnitSrcAdj g' f') (lUnitSrcNat u₁ u₂)
      = (squareTensorRight (B := B)
          ((leftUnitor (B := B) (a := a) (b := b)).inv.naturality u₁) u₂).inv := by
  refine Pseudofunctor.mapAdjunction_mateEquiv comp' _ _ _ _ ?_
  exact Prod.ext (Bicategory.Equivalence.appEquiv_unitSquare
      (leftUnitor (B := B) (a := a) (b := b)) u₁)
    (Bicategory.unitSquare_id u₂)

/-- `ρ` source cell: opposite square is inverse mate. -/
theorem mateEquiv_rUnitSrcNat {g g' : a ⟶ b} {f f' : b ⟶ c}
    (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    Bicategory.mateEquiv (rUnitSrcAdj g f) (rUnitSrcAdj g' f') (rUnitSrcNat u₁ u₂)
      = (squareTensorLeft (B := B) u₁
          ((rightUnitor (B := B) (a := b) (b := c)).hom.naturality u₂)).inv := by
  refine Pseudofunctor.mapAdjunction_mateEquiv comp' _ _ _ _ ?_
  exact Prod.ext (Bicategory.unitSquare_id u₁)
    (Bicategory.Equivalence.appEquiv_unitSquare
      ((rightUnitor (B := B) (a := b) (b := c)).symm') u₂)

/-- `λ` target naturality decomposes as horizontal composite of atomic squares. -/
theorem lUnitTgtNat_eq_hcomp {g g' : a ⟶ b} {f f' : b ⟶ c}
    (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    lUnitTgtNat u₁ u₂
      = Bicategory.leftAdjointSquare.hcomp (assocNat (𝟙 (𝟙 a)) u₁ u₂).hom
          (lUnitNat (u₁ ⊗ₜ u₂)).hom := by
  dsimp only [lUnitTgtNat, Bicategory.leftAdjointSquare.hcomp]
  bicategory

/-- `ρ` target naturality decomposes as horizontal composite of atomic squares. -/
theorem rUnitTgtNat_eq_hcomp {g g' : a ⟶ b} {f f' : b ⟶ c}
    (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    rUnitTgtNat u₁ u₂
      = Bicategory.leftAdjointSquare.hcomp (rUnitInvNat (u₁ ⊗ₜ u₂)).hom
          (assocNat u₁ u₂ (𝟙 (𝟙 c))).hom := by
  dsimp only [rUnitTgtNat, Bicategory.leftAdjointSquare.hcomp]
  bicategory

/-- `λ` target cell mate splits into two atomic mates. -/
theorem mateEquiv_lUnitTgtNat {g g' : a ⟶ b} {f f' : b ⟶ c}
    (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    Bicategory.mateEquiv (lUnitTgtAdj g f) (lUnitTgtAdj g' f') (lUnitTgtNat u₁ u₂)
      = Bicategory.rightAdjointSquare.hcomp
          (Bicategory.mateEquiv (adjAssoc (𝟙 a) g f) (adjAssoc (𝟙 a) g' f')
            (assocNat (𝟙 (𝟙 a)) u₁ u₂).hom)
          (Bicategory.mateEquiv (adjLUnit (g ≫ f)) (adjLUnit (g' ≫ f'))
            (lUnitNat (u₁ ⊗ₜ u₂)).hom) := by
  rw [lUnitTgtNat_eq_hcomp]
  exact Bicategory.mateEquiv_hcomp _ _ _ _ _ _

/-- `ρ` target cell mate splits into two atomic mates. -/
theorem mateEquiv_rUnitTgtNat {g g' : a ⟶ b} {f f' : b ⟶ c}
    (u₁ : g ⟶ g') (u₂ : f ⟶ f') :
    Bicategory.mateEquiv (rUnitTgtAdj g f) (rUnitTgtAdj g' f') (rUnitTgtNat u₁ u₂)
      = Bicategory.rightAdjointSquare.hcomp
          (Bicategory.mateEquiv (adjRUnitInv (g ≫ f)) (adjRUnitInv (g' ≫ f'))
            (rUnitInvNat (u₁ ⊗ₜ u₂)).hom)
          (Bicategory.mateEquiv (adjAssoc g f (𝟙 c)) (adjAssoc g' f' (𝟙 c))
            (assocNat u₁ u₂ (𝟙 (𝟙 c))).hom) := by
  rw [rUnitTgtNat_eq_hcomp]
  exact Bicategory.mateEquiv_hcomp _ _ _ _ _ _

end TricategoryData

end CategoryTheory
