/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.EndComparisonNaturality
public import MathlibExt.CategoryTheory.Monoidal.Functor.Commutator

/-!
# Natural isomorphisms from endomorphism mates

A strong pseudonatural transformation and the specified adjoint equivalence
give a natural isomorphism of endomorphism functors. Its tensor and commutator
laws use that equivalence's chosen unit and counit.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory Pseudofunctor MonoidalCategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B₀ : Type u₁} [Bicategory.{w₁, v₁} B₀]
  {C₀ : Type u₂} [Bicategory.{w₂, v₂} C₀]

/-- The natural isomorphism uses the specified endomorphism mate component. -/
def endComparisonNatIso (P Q : B₀ ⥤ᵖ C₀) (η : P ⟶ Q) (a : B₀)
    (e : P.obj a ≌ Q.obj a) (γ : η.app a ≅ e.hom) :
    (P.toPrelaxFunctor.mapFunctor a a ⋙ EndConjugation.conjugationFunctor e) ≅
      Q.toPrelaxFunctor.mapFunctor a a :=
  NatIso.ofComponents (endComparisonComponent P Q η a e γ)
    (fun f => endComparisonComponent_natural P Q η a e γ f)

@[simp] theorem endComparisonNatIso_app (P Q : B₀ ⥤ᵖ C₀) (η : P ⟶ Q) (a : B₀)
    (e : P.obj a ≌ Q.obj a) (γ : η.app a ≅ e.hom) (X : a ⟶ a) :
    (endComparisonNatIso P Q η a e γ).app X =
      endComparisonComponent P Q η a e γ X := rfl

theorem endComparisonNatIso_tensor (P Q : B₀ ⥤ᵖ C₀) (η : P ⟶ Q) (a : B₀)
    (e : P.obj a ≌ Q.obj a) (γ : η.app a ≅ e.hom) (X Y : a ⟶ a) :
    Functor.LaxMonoidal.μ
        (P.toPrelaxFunctor.mapFunctor a a ⋙ EndConjugation.conjugationFunctor e) X Y ≫
      ((endComparisonNatIso P Q η a e γ).app (X ⊗ Y)).hom =
    (tensorIso ((endComparisonNatIso P Q η a e γ).app X)
      ((endComparisonNatIso P Q η a e γ).app Y)).hom ≫
      Functor.LaxMonoidal.μ (Q.toPrelaxFunctor.mapFunctor a a) X Y :=
  endComparisonComponent_tensor P Q η a e γ X Y

/-- The endomorphism mate intertwines every transported commutator. -/
theorem endComparisonNatIso_commutator
    (P Q : B₀ ⥤ᵖ C₀) (η : P ⟶ Q) (a : B₀)
    (e : P.obj a ≌ Q.obj a) (γ : η.app a ≅ e.hom)
    (X Y : a ⟶ a) (κ : X ≫ Y ≅ Y ≫ X) :
    let H := P.toPrelaxFunctor.mapFunctor a a ⋙ EndConjugation.conjugationFunctor e
    let K := Q.toPrelaxFunctor.mapFunctor a a
    let m := endComparisonNatIso P Q η a e γ
    Functor.Monoidal.commutatorIso H X Y κ ≪≫ tensorIso (m.app Y) (m.app X) =
      tensorIso (m.app X) (m.app Y) ≪≫ Functor.Monoidal.commutatorIso K X Y κ := by
  dsimp only
  apply Functor.Monoidal.commutatorIso_naturality
    (endComparisonNatIso P Q η a e γ)
  exact endComparisonNatIso_tensor P Q η a e γ

end CategoryTheory.Pseudofunctor.StrongTrans
