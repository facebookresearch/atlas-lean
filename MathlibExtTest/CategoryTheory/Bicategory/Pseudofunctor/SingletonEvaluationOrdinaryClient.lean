/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Singleton.Evaluation

/-!
# Component equivalence and evaluation over a singleton source

At independent source and target universes, the chosen component determines the
complete transformation and adjoint equivalence. The required singleton assumptions
depend on whether one is transporting components, lifting modifications, or constructing
strong transformations.
-/

noncomputable section

open CategoryTheory Category Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.SingletonSource

universe wT vT uT wC vC uC

variable {T : Type uT} [Bicategory.{wT, vT} T]
  {C : Type uC} [Bicategory.{wC, vC} C]

local instance ordinaryClientStrongTransHomCategory (P Q : T ⥤ᵖ C) :
    Category.{max uT wC} (Pseudofunctor.StrongTrans P Q) :=
  @Pseudofunctor.StrongTrans.homCategory T
    (inferInstance : Bicategory T) C (inferInstance : Bicategory.{wC, vC} C) P Q

variable [Subsingleton T] (t : T) (P Q : T ⥤ᵖ C)

section Objects

example (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) (a : T) :
    Bicategory.Equivalence (P.obj a) (Q.obj a) := componentEquivalence t P Q e a

example (h : P.obj t ⟶ Q.obj t) (a : T) : P.obj a ⟶ Q.obj a := componentApp t P Q h a

example (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    componentEquivalence t P Q e t = e := componentEquivalence_point t P Q e

example {η θ : P ⟶ Q} (U V : η ≅ θ) (h : modIsoApp U t = modIsoApp V t) : U = V :=
  modIso_ext_component t U V h

end Objects

section Arrows

variable [∀ a b : T, Subsingleton (a ⟶ b)]

example (h : P.obj t ⟶ Q.obj t) {a b : T} (f : a ⟶ b) :
    P.map f ≫ componentApp t P Q h b ≅ componentApp t P Q h a ≫ Q.map f :=
  componentNaturality t P Q h f

example (h : P.obj t ⟶ Q.obj t) (f : t ⟶ t) :
    componentNaturality t P Q h f =
      whiskerRightIso (eqToIso (congrArg P.map (Subsingleton.elim f (𝟙 t)))) h ≪≫
        whiskerRightIso (P.mapId t) h ≪≫ λ_ h ≪≫ (ρ_ h).symm ≪≫
          whiskerLeftIso h (Q.mapId t).symm ≪≫
            whiskerLeftIso h (eqToIso (congrArg Q.map (Subsingleton.elim f (𝟙 t)))).symm :=
  componentNaturality_point t P Q h f

example (η θ : P ⟶ Q) (h : η.app t = θ.app t) : η = θ := strongTrans_ext_component t η θ h

example {η θ : P ⟶ Q} (Γ : η.app t ⟶ θ.app t) : η ⟶ θ := modificationOfComponent t Γ

example {η θ : P ⟶ Q} (Γ : η.app t ⟶ θ.app t) :
    (modificationOfComponent t Γ).as.app t = Γ := modificationOfComponent_app t Γ

example : (Pseudofunctor.StrongTrans.appFunctor P Q t).FullyFaithful :=
  evaluationFullyFaithful t P Q

example {η θ : P ⟶ Q} (I : η.app t ≅ θ.app t) : η ≅ θ := liftComponentIso t I

example {η θ : P ⟶ Q} (I : η.app t ≅ θ.app t) :
    (Pseudofunctor.StrongTrans.appFunctor P Q t).mapIso (liftComponentIso t I) = I :=
  liftComponentIso_map t I

example (E F : Bicategory.Equivalence P Q) (h :
    Bicategory.Equivalence.appEquiv E t = Bicategory.Equivalence.appEquiv F t) : E = F :=
  equivalence_ext_component t E F h

end Arrows

section TwoCells

variable [∀ a b : T, Subsingleton (a ⟶ b)]
  [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)]
  (h : P.obj t ⟶ Q.obj t) (e : Bicategory.Equivalence (P.obj t) (Q.obj t))

example : P ⟶ Q := componentTransformation t P Q h

example : (componentTransformation t P Q h).app t = h := componentTransformation_app_point t P Q h

example : (componentTransformation t P Q h).naturality (𝟙 t) =
    whiskerRightIso (P.mapId t) h ≪≫ λ_ h ≪≫ (ρ_ h).symm ≪≫
      whiskerLeftIso h (Q.mapId t).symm := componentTransformation_naturality_point t P Q h

example : P ⟶ Q := componentStrongTrans t P Q e

example : (componentStrongTrans t P Q e).app t = e.hom := componentStrongTrans_app_point t P Q e

example : (componentStrongTrans t P Q e).naturality (𝟙 t) =
    whiskerRightIso (P.mapId t) e.hom ≪≫ λ_ e.hom ≪≫ (ρ_ e.hom).symm ≪≫
      whiskerLeftIso e.hom (Q.mapId t).symm := componentStrongTrans_naturality_point t P Q e

example (a : T) : (componentEquivalence t P Q e a).hom = (componentStrongTrans t P Q e).app a :=
  componentEquivalence_hom t P Q e a

example : Bicategory.Equivalence P Q := equivalenceOfComponent t P Q e

example : (equivalenceOfComponent t P Q e).hom = componentStrongTrans t P Q e :=
  equivalenceOfComponent_hom t P Q e

example : (equivalenceOfComponent t P Q e).hom.app t = e.hom :=
  equivalenceOfComponent_hom_app_point t P Q e

example : (equivalenceOfComponent t P Q e).inv.app t = e.inv :=
  equivalenceOfComponent_inv_app_point t P Q e

example : modIsoApp (equivalenceOfComponent t P Q e).unit t = e.unit :=
  equivalenceOfComponent_unit_app_point t P Q e

example : modIsoApp (equivalenceOfComponent t P Q e).counit t = e.counit :=
  equivalenceOfComponent_counit_app_point t P Q e

example : Bicategory.Equivalence.appEquiv (equivalenceOfComponent t P Q e) t = e :=
  equivalenceOfComponent_appEquiv_point t P Q e

example (E : Bicategory.Equivalence P Q) :
    equivalenceOfComponent t P Q (Bicategory.Equivalence.appEquiv E t) = E :=
  equivalenceOfComponent_roundtrip t E

end TwoCells

end CategoryTheory.Pseudofunctor.SingletonSource
