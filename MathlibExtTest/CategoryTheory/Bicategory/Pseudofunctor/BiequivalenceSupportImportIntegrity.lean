/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Adjunction.Equivalence
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransExt
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityModificationComponents
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
import MathlibExt.CategoryTheory.Functor.EssSurj
import MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.StrongTransTests

/-!
# Complete public imports of bicategory biequivalence support

This client imports every support owner directly and retains the original
StrongTransTests module. The examples use complete pseudofunctors, adjoint
equivalences, component functors and modification isomorphisms with independent
universes, original caps and arbitrary modifications.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace MathlibExtTest.Bicategory.BiequivalenceSupportImportIntegrity

noncomputable section

universe wA wB wC wD vA vB vC vD uA uB uC uD

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {D : Type uD} [Bicategory.{wD, vD} D]

example {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) [IsIso adj.unit] [IsIso adj.counit] :
    Bicategory.Equivalence a b :=
  Bicategory.Adjunction.toEquivalence adj

example {a b : B} (e : Bicategory.Equivalence a b) :
    Bicategory.Equivalence b a :=
  Bicategory.Equivalence.symm e

example (F : A ⥤ᵖ B) (G : C ⥤ᵖ D) : A × C ⥤ᵖ B × D :=
  Pseudofunctor.prodMap F G

variable {F G : B ⥤ᵖ C}

example (η : F ⟶ G) (a b : B) :
    F.toPrelaxFunctor.mapFunctor a b ⋙ Bicategory.postcomp (F.obj a) (η.app b) ≅
      G.toPrelaxFunctor.mapFunctor a b ⋙ Bicategory.precomp (G.obj b) (η.app a) :=
  Pseudofunctor.StrongTrans.conjNatIso η a b

example (H : A ⥤ᵖ B) (η : F ⟶ G) : H.comp F ⟶ H.comp G :=
  Pseudofunctor.pfWhiskerLeft H η

example (H : C ⥤ᵖ D) (η : F ⟶ G) : F.comp H ⟶ G.comp H :=
  Pseudofunctor.pfWhiskerRight η H

example (H : C ⥤ᵖ D) :
    Pseudofunctor.pfWhiskerRight (𝟙 F) H ≅ 𝟙 (F.comp H) :=
  Pseudofunctor.pfWhiskerRightOne F H

example {η θ : F ⟶ G} (I : η ≅ θ) (a : B) :
    η.app a ≅ θ.app a :=
  Pseudofunctor.modIsoApp I a

example (a : B) : (F ⟶ G) ⥤ (F.obj a ⟶ G.obj a) :=
  Pseudofunctor.StrongTrans.appFunctor F G a

example {η θ : F ⟶ G} (h : η = θ) (a : B) :
    HEq ((eqToIso h).hom.as.app a) (𝟙 (η.app a)) :=
  Pseudofunctor.StrongTrans.eqToIso_hom_app_heq h a

example {η θ : F ⟶ G} (h : η = θ) (a : B) :
    HEq ((eqToIso h).inv.as.app a) (𝟙 (η.app a)) :=
  Pseudofunctor.StrongTrans.eqToIso_inv_app_heq h a

example (e : Bicategory.Equivalence F G) (a : B) :
    Bicategory.Equivalence (F.obj a) (G.obj a) :=
  Bicategory.Equivalence.appEquiv e a

section OrdinaryCategories

universe vX vY vZ uX uY uZ

variable {X : Type uX} [Category.{vX} X]
variable {Y : Type uY} [Category.{vY} Y]
variable {Z : Type uZ} [Category.{vZ} Z]

example (P : X ⥤ Y) (Q : Y ⥤ Z) [(P ⋙ Q).EssSurj] : Q.EssSurj :=
  Functor.essSurj_of_comp P Q

end OrdinaryCategories

end
end MathlibExtTest.Bicategory.BiequivalenceSupportImportIntegrity

#print axioms CategoryTheory.Bicategory.Adjunction.toEquivalence
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.appFunctor
#print axioms CategoryTheory.Bicategory.Equivalence.appEquiv
