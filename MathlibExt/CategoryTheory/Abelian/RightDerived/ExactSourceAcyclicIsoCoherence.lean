/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceAcyclicComparisonIso
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceMapComposition
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceTargetTransport

/-!
# Source and exact-target coherence of acyclic comparison isomorphisms

The original coefficient-acyclicity condition passes through an exact target
functor and composes through two exact source functors. The canonical natural
isomorphisms retain the same source-composition and exact-target maps, with
native associators. Their inverse maps retain the reverse source composition.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uA vA uB vB uC vC uD vD uE vE

namespace CategoryTheory.Functor.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasInjectiveResolutions B]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (S : A ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (P : A ⥤ D) [P.Additive] [PreservesFiniteLimits P]
  (F : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  (e : P ≅ S ⋙ F)
  (hA : ∀ I : A, Injective I → ∀ n : ℕ,
    IsZero ((F.rightDerived (n + 1)).obj (S.obj I)))

include hA in
/-- An exact target retains the actual coefficient acyclicity on source injectives. -/
theorem exactSource_injectiveAcyclicity_target
    (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] :
    ∀ I : A, Injective I → ∀ n : ℕ,
      IsZero (((F ⋙ U).rightDerived (n + 1)).obj (S.obj I)) := by
  intro I hI n
  exact ((F.rightDerivedCompIso U (n + 1)).app (S.obj I)).isZero_iff.mpr
    (U.map_isZero (hA I hI n))

/-- Canonical acyclic comparisons retain exact-target transport with native associators. -/
theorem rightDerivedExactSourceIso_target_coherence
    (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (n : ℕ) :
    rightDerivedExactSourceIso S (P ⋙ U) (F ⋙ U)
        (Functor.isoWhiskerRight e U ≪≫ Functor.associator S F U)
        (exactSource_injectiveAcyclicity_target S F hA U) n ≪≫
        Functor.isoWhiskerLeft S (F.rightDerivedCompIso U n) =
      P.rightDerivedCompIso U n ≪≫
        Functor.isoWhiskerRight (rightDerivedExactSourceIso S P F e hA n) U ≪≫
        Functor.associator S (F.rightDerived n) U := by
  have he : (Functor.isoWhiskerRight e U ≪≫ Functor.associator S F U).hom =
      whiskerRight e.hom U := by
    apply NatTrans.ext
    funext X
    change U.map (e.hom.app X) ≫ 𝟙 _ = U.map (e.hom.app X)
    exact Category.comp_id _
  apply Iso.ext
  apply NatTrans.ext
  funext X
  change (rightDerivedExactSourceMap S (P ⋙ U) (F ⋙ U)
      (Functor.isoWhiskerRight e U ≪≫ Functor.associator S F U).hom n).app X ≫
      (F.rightDerivedCompIso U n).hom.app (S.obj X) =
    (P.rightDerivedCompIso U n).hom.app X ≫
      (U.map ((rightDerivedExactSourceMap S P F e.hom n).app X) ≫ 𝟙 _)
  rw [he, Category.comp_id]
  exact congrArg (fun η => η.app X)
    (rightDerivedExactSourceMap_target_transport S P F e.hom U n)

section Composition

variable (T : B ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (Q : B ⥤ D) [Q.Additive] [PreservesFiniteLimits Q]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
  (f : P ≅ S ⋙ Q) (g : Q ≅ T ⋙ G)
  (hS : ∀ I : A, Injective I → ∀ n : ℕ,
    IsZero ((Q.rightDerived (n + 1)).obj (S.obj I)))
  (hT : ∀ J : B, Injective J → ∀ n : ℕ,
    IsZero ((G.rightDerived (n + 1)).obj (T.obj J)))

include g hS hT in
/-- Two acyclic source changes give the same actual acyclicity for the composite. -/
theorem exactSource_injectiveAcyclicity_comp :
    ∀ I : A, Injective I → ∀ n : ℕ,
      IsZero ((G.rightDerived (n + 1)).obj ((S ⋙ T).obj I)) := by
  intro I hI n
  exact ((rightDerivedExactSourceIso T Q G g hT (n + 1)).app (S.obj I)).isZero_iff.mp
    (hS I hI n)

/-- The canonical source comparison Isos compose in the same original order. -/
theorem rightDerivedExactSourceIso_comp (n : ℕ) :
    rightDerivedExactSourceIso S P Q f hS n ≪≫
        Functor.isoWhiskerLeft S (rightDerivedExactSourceIso T Q G g hT n) ≪≫
        (Functor.associator S T (G.rightDerived n)).symm =
      rightDerivedExactSourceIso (S ⋙ T) P G
        (f ≪≫ Functor.isoWhiskerLeft S g ≪≫ (Functor.associator S T G).symm)
        (exactSource_injectiveAcyclicity_comp S T Q G g hS hT) n := by
  apply Iso.ext
  have he : (f ≪≫ Functor.isoWhiskerLeft S g ≪≫
      (Functor.associator S T G).symm).hom =
    f.hom ≫ whiskerLeft S g.hom ≫ (Functor.associator S T G).inv := rfl
  change rightDerivedExactSourceMap S P Q f.hom n ≫
      whiskerLeft S (rightDerivedExactSourceMap T Q G g.hom n) ≫
      (Functor.associator S T (G.rightDerived n)).inv =
    rightDerivedExactSourceMap (S ⋙ T) P G
      (f ≪≫ Functor.isoWhiskerLeft S g ≪≫ (Functor.associator S T G).symm).hom n
  rw [he]
  exact rightDerivedExactSourceMap_comp S T P Q G f.hom g.hom n

/-- The inverse maps retain the reverse source-comparison order. -/
theorem rightDerivedExactSourceIso_comp_inv (n : ℕ) :
    (rightDerivedExactSourceIso (S ⋙ T) P G
        (f ≪≫ Functor.isoWhiskerLeft S g ≪≫ (Functor.associator S T G).symm)
        (exactSource_injectiveAcyclicity_comp S T Q G g hS hT) n).inv =
      (Functor.associator S T (G.rightDerived n)).hom ≫
        whiskerLeft S (rightDerivedExactSourceIso T Q G g hT n).inv ≫
        (rightDerivedExactSourceIso S P Q f hS n).inv := by
  have h := (congrArg Iso.inv (rightDerivedExactSourceIso_comp S P T Q G f g hS hT n)).symm
  change (rightDerivedExactSourceIso (S ⋙ T) P G
      (f ≪≫ Functor.isoWhiskerLeft S g ≪≫ (Functor.associator S T G).symm)
      (exactSource_injectiveAcyclicity_comp S T Q G g hS hT) n).inv =
    ((Functor.associator S T (G.rightDerived n)).hom ≫
      whiskerLeft S (rightDerivedExactSourceIso T Q G g hT n).inv) ≫
      (rightDerivedExactSourceIso S P Q f hS n).inv at h
  simpa only [Category.assoc] using h

end Composition

end CategoryTheory.Functor.RightDerived
