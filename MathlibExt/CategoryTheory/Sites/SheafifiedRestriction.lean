/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import MathlibExt.CategoryTheory.Yoneda.UliftRestriction

/-!
# Sheafified restriction along a functor

For an arbitrary `F : C ⥤ D` between sites `(C,J)` and `(D,K)`, sheafified restriction sends
`P : Sheaf K A` to the source sheafification of `F.op ⋙ P.obj`.
It requires only `HasWeakSheafify J A`.
If `F` is cocontinuous for the site topologies and `F.op` has pointwise right Kan extensions
for every source presheaf, this functor is left adjoint to the sheaf-valued right Kan extension.
The conclusion is an ordinary adjunction under weak sheafification.
-/

@[expose] public section

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃ w

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable (F : C ⥤ D) (A : Type u₃) [Category.{v₃} A]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- For categories `C`, `D`, `A`, topologies `J` on `C` and `K` on `D`, and
`HasWeakSheafify J A`, the functor `Sheaf K A ⥤ Sheaf J A` sends `P` to
`(presheafToSheaf J A).obj (F.op ⋙ P.obj)` and `η : P ⟶ Q` to
`(presheafToSheaf J A).map (whiskerLeft F.op η.hom)`. It sends identities to identities and
composites to composites. No continuity or cocontinuity of `F` is assumed. -/
noncomputable def sheafifiedRestriction [HasWeakSheafify J A] :
    Sheaf K A ⥤ Sheaf J A :=
  sheafToPresheaf K A ⋙
    (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj F.op ⋙ presheafToSheaf J A

/-- For `HasWeakSheafify J A`, the natural isomorphism
`(𝟭 C).sheafifiedRestriction A J J ≅ 𝟭 (Sheaf J A)` has, at `P : Sheaf J A`, underlying
forward map `sheafifyLift J (𝟙 P.obj) P.property` and inverse `toSheafify J P.obj`.
These maps compose to identities in both orders. -/
noncomputable def sheafifiedRestrictionIdIso [HasWeakSheafify J A] :
    (𝟭 C).sheafifiedRestriction A J J ≅ 𝟭 (Sheaf J A) :=
  (sheafificationNatIso J A).symm

/-- For `HasWeakSheafify J A` and site continuity `F.IsContinuous J K`,
`F.sheafifiedRestriction A J K ≅ F.sheafPushforwardContinuous A J K` is natural in target
sheaves `P`. Its underlying forward component is the sheafification lift of the identity
on `F.op ⋙ P.obj`, and its inverse is `toSheafify J (F.op ⋙ P.obj)`.
Both composites are identities. Cocontinuity is not assumed. -/
noncomputable def sheafifiedRestrictionIsoOfContinuous
    [HasWeakSheafify J A] [F.IsContinuous J K] :
    F.sheafifiedRestriction A J K ≅ F.sheafPushforwardContinuous A J K :=
  isoWhiskerRight
      (F.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
      (presheafToSheaf J A) ≪≫
    isoWhiskerLeft (F.sheafPushforwardContinuous A J K)
      (sheafificationNatIso J A).symm

/-- For `HasWeakSheafify J A`, `F.IsCocontinuous J K`, and
`F.op.HasPointwiseRightKanExtension P` for every `P : Cᵒᵖ ⥤ A`, the adjunction is
`F.sheafifiedRestriction A J K ⊣ F.sheafPushforwardCocontinuous A J K`.
Its unit at `P : Sheaf K A` has underlying map
`(F.op.ranAdjunction A).unit.app P.obj ≫ F.op.ran.map (toSheafify J (F.op ⋙ P.obj))`.
Its counit at `Q : Sheaf J A` has underlying map
`sheafifyLift J ((F.op.ranAdjunction A).counit.app Q.obj) Q.property`. The unit and counit satisfy
`L.map (unit.app P) ≫ counit.app (L.obj P) = 𝟙 _` and
`unit.app (R.obj Q) ≫ R.map (counit.app Q) = 𝟙 _`, for the displayed left and right functors
`L` and `R`. No site continuity or finite-limit preservation is assumed. -/
noncomputable def sheafifiedRestrictionAdjunction
    [F.IsCocontinuous J K] [HasWeakSheafify J A]
    [∀ P : Cᵒᵖ ⥤ A, F.op.HasPointwiseRightKanExtension P] :
    F.sheafifiedRestriction A J K ⊣ F.sheafPushforwardCocontinuous A J K :=
  ((F.op.ranAdjunction A).comp (sheafificationAdjunction J A)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf K A) (Functor.FullyFaithful.id _)
    (Iso.refl _)
    (F.sheafPushforwardCocontinuousCompSheafToPresheafIso A J K).symm

/-- For `J.Subcanonical`, `K.Subcanonical`, `HasWeakSheafify J (Type (max v₁ v₂ w))` and
`hF : F.FullyFaithful`, restriction followed by source sheafification sends the raised
representable of `F.obj X` to the raised representable of `X`, naturally in `X : C`.
The common value universe is `max v₁ v₂ w`; the source and target hom universes are
independent. At `X`, its underlying forward map is
`sheafifyLift J ((hF.compUliftYonedaRestrictionIso).hom.app X) _`, where the presheaf map sends
`ULift.up g` to `ULift.up (hF.preimage g)`. Its underlying inverse is
`(F.uliftYonedaComparison).app X ≫ toSheafify J _`, where the first map sends `ULift.up f` to
`ULift.up (F.map f)`. Neither continuity nor cocontinuity is assumed. -/
noncomputable def compUliftYonedaSheafifiedRestrictionIso
    [J.Subcanonical] [K.Subcanonical]
    [HasWeakSheafify J (Type max v₁ v₂ w)]
    (hF : F.FullyFaithful) :
    F ⋙ GrothendieckTopology.uliftYoneda.{max v₁ w} K ⋙
        F.sheafifiedRestriction (Type max v₁ v₂ w) J K ≅
      GrothendieckTopology.uliftYoneda.{max v₂ w} J := by
  dsimp only [sheafifiedRestriction]
  exact
    isoWhiskerRight
        (isoWhiskerLeft F
          (GrothendieckTopology.uliftYonedaCompSheafToPresheaf K))
        ((whiskeringLeft Cᵒᵖ Dᵒᵖ (Type max v₁ v₂ w)).obj F.op ⋙
          presheafToSheaf J (Type max v₁ v₂ w)) ≪≫
      isoWhiskerRight hF.compUliftYonedaRestrictionIso
        (presheafToSheaf J (Type max v₁ v₂ w)) ≪≫
      isoWhiskerRight
        (GrothendieckTopology.uliftYonedaCompSheafToPresheaf J).symm
        (presheafToSheaf J (Type max v₁ v₂ w)) ≪≫
      (isoWhiskerLeft
        (GrothendieckTopology.uliftYoneda.{max v₂ w} J)
        (sheafificationNatIso J (Type max v₁ v₂ w))).symm

end CategoryTheory.Functor
