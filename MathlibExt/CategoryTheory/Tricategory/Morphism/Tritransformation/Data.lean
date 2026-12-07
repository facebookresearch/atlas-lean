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

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Data
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Composition
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Tritransformations — data layer after Gurski Definition 3.3.6

Data for tritransformations, following Gurski Definition 3.3.6.

-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

namespace Tricategory

/-! ## The two sides of `θ` -/

section Sides

variable {S : Type u₁} [TricategoryStruct.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryStruct.{x₂, w₂, v₂, u₂} T]

/-- The **source** of `θ`: apply `F`, then post-compose with `θ_b`.
Uses canonical `TricategoryStruct.postComp`. -/
abbrev tritransSrc (F G : TrihomData S T) (app : ∀ a : S, F.obj a ⟶ G.obj a) (a b : S) :
    (a ⟶ b) ⥤ᵖ (F.obj a ⟶ G.obj b) :=
  (F.homPf a b).comp (TricategoryStruct.postComp (F.obj a) (app b))

/-- The **target** of `θ`: apply `G`, then pre-compose with `θ_a`.
Uses canonical `TricategoryStruct.preComp`. -/
abbrev tritransTgt (F G : TrihomData S T) (app : ∀ a : S, F.obj a ⟶ G.obj a) (a b : S) :
    (a ⟶ b) ⥤ᵖ (F.obj a ⟶ G.obj b) :=
  (G.homPf a b).comp (TricategoryStruct.preComp (app a) (G.obj b))

/-- **Gurski Definition 3.3.6, data layer.** A tritransformation `F ⟶ G`:
a family of 1-cells and, for each pair, an adjoint equivalence of pseudofunctors.
`Π` and `M` and the three axioms are not stated here. -/
structure TritransData (F G : TrihomData S T) where
  /-- Component 1-cells `θ_a : F a ⟶ G a`. -/
  app (a : S) : F.obj a ⟶ G.obj a
  /-- `θ` as adjoint equivalence in functor bicategory. -/
  theta (a b : S) :
    Bicategory.Equivalence (tritransSrc F G app a b) (tritransTgt F G app a b)

namespace TritransData

variable {F G : TrihomData S T} (θ : TritransData F G)

/-- Component at a 1-cell: `F u ≫ θ_b ⟶ θ_a ≫ G u`. -/
abbrev thetaApp {a b : S} (u : a ⟶ b) :
    F.map₁ u ≫ θ.app b ⟶ θ.app a ≫ G.map₁ u :=
  ((θ.theta a b).hom.app u : _)

/-- Naturality projection, not a field. -/
abbrev thetaNat {a b : S} {u v : a ⟶ b} (η : u ⟶ v) :
    (F.map₂ η ▷ₜ θ.app b) ≫ θ.thetaApp v ≅ θ.thetaApp u ≫ (θ.app a ◁ₜ G.map₂ η) :=
  ((θ.theta a b).hom.naturality η : _)

/-- Componentwise equivalence in hom bicategory, using `appEquiv`. -/
def thetaEquiv {a b : S} (u : a ⟶ b) : (F.map₁ u ≫ θ.app b) ≌ (θ.app a ≫ G.map₁ u) :=
  Bicategory.Equivalence.appEquiv (θ.theta a b) u

@[simp] lemma thetaEquiv_hom {a b : S} (u : a ⟶ b) :
    (θ.thetaEquiv u).hom = θ.thetaApp u := rfl

end TritransData

end Sides

/-! ## Statements of `Π` and `M` -/

section Cells

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]

namespace TritransData

variable {F G : TrihomData S T} (θ : TritransData F G) {a b c : S}

/-- Source of `Π`. -/
abbrev piSrc (f : a ⟶ b) (g : b ⟶ c) :
    (F.map₁ f ≫ F.map₁ g) ≫ θ.app c ⟶ θ.app a ≫ G.map₁ (f ≫ g) :=
  (F.chiApp f g ▷ₜ θ.app c) ≫ θ.thetaApp (f ≫ g)

/-- Target of `Π`. -/
abbrev piTgt (f : a ⟶ b) (g : b ⟶ c) :
    (F.map₁ f ≫ F.map₁ g) ≫ θ.app c ⟶ θ.app a ≫ G.map₁ (f ≫ g) :=
  α_ₜ (F.map₁ f) (F.map₁ g) (θ.app c) ≫
    (F.map₁ f ◁ₜ θ.thetaApp g) ≫
    (TricategoryData.associator (B := T)).inv.app (F.map₁ f, θ.app b, G.map₁ g) ≫
    (θ.thetaApp f ▷ₜ G.map₁ g) ≫
    α_ₜ (θ.app a) (G.map₁ f) (G.map₁ g) ≫
    (θ.app a ◁ₜ G.chiApp f g)

/-- Source of `M`. -/
abbrev mSrc (a : S) : 𝟙 (F.obj a) ≫ θ.app a ⟶ θ.app a ≫ G.map₁ (𝟙 a) :=
  (F.iotaApp a ▷ₜ θ.app a) ≫ θ.thetaApp (𝟙 a)

/-- Target of `M`: left unitor then inverse right unitor, then `G` unit. -/
abbrev mTgt (a : S) : 𝟙 (F.obj a) ≫ θ.app a ⟶ θ.app a ≫ G.map₁ (𝟙 a) :=
  lUnit₂ (θ.app a) ≫ rUnit₂Inv (θ.app a) ≫ (θ.app a ◁ₜ G.iotaApp a)

end TritransData

end Cells

/-! ## Non-vacuity: identity tritransformation data -/

section Identity

variable (S : Type u₁) [TricategoryData.{x₁, w₁, v₁, u₁} S]

/-- Constructs identity tritransformation data on `TrihomData.id`. -/
def TritransData.id : TritransData (TrihomData.id S) (TrihomData.id S) where
  app a := 𝟙 a
  theta a b := by
    refine Bicategory.Equivalence.trans
      (Pseudofunctor.compIdCompEquiv (TricategoryStruct.unitR (B := S) a b)) ?_
    exact Bicategory.Equivalence.trans
      (Bicategory.Equivalence.trans TricategoryData.rightUnitor
        (Bicategory.Equivalence.symm' (TricategoryData.leftUnitor (a := a) (b := b))))
      (Bicategory.Equivalence.symm'
        (Pseudofunctor.compIdCompEquiv (TricategoryStruct.unitL (B := S) a b)))

@[simp] lemma TritransData.id_app (a : S) : (TritransData.id S).app a = 𝟙 a := rfl

end Identity

end Tricategory

end CategoryTheory
