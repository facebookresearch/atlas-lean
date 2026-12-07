/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.EndComparisonNatIso

/-!
# Ordinary clients of the endomorphism comparison natural isomorphism

These examples use the natural isomorphism through an ordinary import, so they
see exactly the exposed surface of
`MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.EndComparisonNatIso`.

All three public declarations are exercised at independent bicategory universe
levels. The supplied data is pinned throughout: the isomorphism is read at the
given adjoint equivalence `e` and the given identification `γ : η.app a ≅ e.hom`,
its components are the same endomorphism mate components, and the counit inside
them stays the counit of `e`. The commutator statement is used at an arbitrary
isomorphism `κ : X ≫ Y ≅ Y ≫ X`, which is a hypothesis of the statement and not
a braiding law of the ambient bicategory: no commutativity is assumed anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace MathlibExtTest.Bicategory.Pseudofunctor.EndComparisonNatIsoOrdinaryClient

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.MonoidalCategory
open CategoryTheory.Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B₀ : Type u₁} [Bicategory.{w₁, v₁} B₀]
  {C₀ : Type u₂} [Bicategory.{w₂, v₂} C₀]
  (P Q : B₀ ⥤ᵖ C₀) (η : P ⟶ Q) (a : B₀)
  (e : P.obj a ≌ Q.obj a) (γ : η.app a ≅ e.hom)

section Isomorphism

/-- The natural isomorphism between the conjugated source endomorphism functor
and the target endomorphism functor. -/
example :
    (P.toPrelaxFunctor.mapFunctor a a ⋙
        Bicategory.EndConjugation.conjugationFunctor e) ≅
      Q.toPrelaxFunctor.mapFunctor a a :=
  endComparisonNatIso P Q η a e γ

/-- It is assembled from the supplied components by `NatIso.ofComponents`, with
the module's own naturality as the square. -/
example :
    endComparisonNatIso P Q η a e γ =
      NatIso.ofComponents (endComparisonComponent P Q η a e γ)
        (fun f => endComparisonComponent_natural P Q η a e γ f) :=
  rfl

/-- Its component at an endomorphism is the supplied mate component, read at the
same `e` and `γ`. -/
example (X : a ⟶ a) :
    (endComparisonNatIso P Q η a e γ).app X =
      endComparisonComponent P Q η a e γ X :=
  endComparisonNatIso_app P Q η a e γ X

end Isomorphism

section Tensor

/-- The tensor equation of the natural isomorphism, against the lax monoidal
structure maps of both endomorphism functors. -/
example (X Y : a ⟶ a) :
    Functor.LaxMonoidal.μ
        (P.toPrelaxFunctor.mapFunctor a a ⋙
          Bicategory.EndConjugation.conjugationFunctor e) X Y ≫
      ((endComparisonNatIso P Q η a e γ).app (X ⊗ Y)).hom =
    (tensorIso ((endComparisonNatIso P Q η a e γ).app X)
      ((endComparisonNatIso P Q η a e γ).app Y)).hom ≫
      Functor.LaxMonoidal.μ (Q.toPrelaxFunctor.mapFunctor a a) X Y :=
  endComparisonNatIso_tensor P Q η a e γ X Y

end Tensor

section Commutator

/-- The commutator equation at an arbitrary isomorphism `κ : X ≫ Y ≅ Y ≫ X`,
supplied as a hypothesis rather than taken from a braiding. -/
example (X Y : a ⟶ a) (κ : X ≫ Y ≅ Y ≫ X) :
    let H := P.toPrelaxFunctor.mapFunctor a a ⋙
      Bicategory.EndConjugation.conjugationFunctor e
    let K := Q.toPrelaxFunctor.mapFunctor a a
    let m := endComparisonNatIso P Q η a e γ
    Functor.Monoidal.commutatorIso H X Y κ ≪≫ tensorIso (m.app Y) (m.app X) =
      tensorIso (m.app X) (m.app Y) ≪≫ Functor.Monoidal.commutatorIso K X Y κ :=
  endComparisonNatIso_commutator P Q η a e γ X Y κ

/-- The same equation at the swapped-argument commutator `κ.symm`, which the
statement accepts because `κ` is arbitrary. -/
example (X Y : a ⟶ a) (κ : X ≫ Y ≅ Y ≫ X) :
    let H := P.toPrelaxFunctor.mapFunctor a a ⋙
      Bicategory.EndConjugation.conjugationFunctor e
    let K := Q.toPrelaxFunctor.mapFunctor a a
    let m := endComparisonNatIso P Q η a e γ
    Functor.Monoidal.commutatorIso H Y X κ.symm ≪≫
        tensorIso (m.app X) (m.app Y) =
      tensorIso (m.app Y) (m.app X) ≪≫
        Functor.Monoidal.commutatorIso K Y X κ.symm :=
  endComparisonNatIso_commutator P Q η a e γ Y X κ.symm

end Commutator

end MathlibExtTest.Bicategory.Pseudofunctor.EndComparisonNatIsoOrdinaryClient

end

#print axioms CategoryTheory.Pseudofunctor.StrongTrans.endComparisonNatIso
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.endComparisonNatIso_tensor
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.endComparisonNatIso_commutator
