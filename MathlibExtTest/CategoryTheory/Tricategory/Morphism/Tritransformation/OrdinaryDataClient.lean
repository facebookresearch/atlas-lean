/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Morphism.Tritransformation.Data

/-! # Importing native tritransformation data

These examples use unrelated source and target universe towers. They check the
adjoint equivalence of hom-pseudofunctors, its component and naturality, the two
boundary words for each modification, and the identity constructor on `TrihomData.id`.
-/

namespace CategoryTheory.Tricategory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

section Boundaries

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {F G : TrihomData S T} (θ : TritransData F G) {a b c : S}

example (app : ∀ a : S, F.obj a ⟶ G.obj a)
    (e : ∀ a b : S, (F.homPf a b).comp (postComp (F.obj a) (app b)) ≌
      (G.homPf a b).comp (preComp (app a) (G.obj b))) : TritransData F G :=
  ⟨app, e⟩

example : (F.homPf a b).comp (postComp (F.obj a) (θ.app b)) ≌
    (G.homPf a b).comp (preComp (θ.app a) (G.obj b)) := θ.theta a b

example (f : a ⟶ b) : (θ.thetaEquiv f).hom = (θ.theta a b).hom.app f :=
  θ.thetaEquiv_hom f

example {f g : a ⟶ b} (η : f ⟶ g) :
    (F.map₂ η ▷ₜ θ.app b) ≫ θ.thetaApp g ≅ θ.thetaApp f ≫ (θ.app a ◁ₜ G.map₂ η) :=
  θ.thetaNat η

example (f : a ⟶ b) (g : b ⟶ c) :
    θ.piSrc f g = (F.chiApp f g ▷ₜ θ.app c) ≫ θ.thetaApp (f ≫ g) := rfl

example (f : a ⟶ b) (g : b ⟶ c) :
    θ.piTgt f g =
      α_ₜ (F.map₁ f) (F.map₁ g) (θ.app c) ≫
      (F.map₁ f ◁ₜ θ.thetaApp g) ≫
      (TricategoryData.associator (B := T)).inv.app (F.map₁ f, θ.app b, G.map₁ g) ≫
      (θ.thetaApp f ▷ₜ G.map₁ g) ≫
      α_ₜ (θ.app a) (G.map₁ f) (G.map₁ g) ≫ (θ.app a ◁ₜ G.chiApp f g) := rfl

example (a : S) : θ.mSrc a = (F.iotaApp a ▷ₜ θ.app a) ≫ θ.thetaApp (𝟙 a) := rfl

example (a : S) :
    θ.mTgt a = lUnit₂ (θ.app a) ≫ rUnit₂Inv (θ.app a) ≫ (θ.app a ◁ₜ G.iotaApp a) := rfl

end Boundaries

section Identity

variable (S : Type u₁) [TricategoryData.{x₁, w₁, v₁, u₁} S]

example : TritransData (TrihomData.id S) (TrihomData.id S) := TritransData.id S

example (a : S) : (TritransData.id S).app a = 𝟙 a := TritransData.id_app S a

example (a b : S) :
    tritransSrc (TrihomData.id S) (TrihomData.id S) (fun c => 𝟙 c) a b ≌
    tritransTgt (TrihomData.id S) (TrihomData.id S) (fun c => 𝟙 c) a b :=
  (TritransData.id S).theta a b

end Identity

end CategoryTheory.Tricategory
