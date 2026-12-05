/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHOrdinaryPointChoice

/-!
# The pointed homotopy category as the underlying category of its derived self-enrichment

For a pair of replacement records of `PointedCGWH = Under CGWH.point` whose ordinary point maps
are bijective, the ordinary point functor from the pointed homotopy category to the ordinary
category underlying the derived self-enrichment is an equivalence. It is the identity on objects;
its inverse is the identity on objects and sends a point to its unique ordinary preimage; the unit
and counit have identity components.

This applies to the actual pair and to the iterated/horn pair, whose point maps are bijective by
the computation of the representing arrow as the derived right unitor. The underlying categories
of the two derived self-enrichments are equivalent through the underlying functors of the
replacement-choice enriched functor and its exact inverse, with identity unit and counit
components. The equivalence of the iterated/horn pair is the equivalence of the actual pair
followed by this comparison, and its inverse functor is the comparison inverse followed by the
inverse of the actual pair.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWH

open DerivedTensorSource ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

section Bijective

variable (q : CofibrantReplacementData (C := PointedCGWH.{u, v}))
  (r : FibrantReplacementData (C := PointedCGWH.{u, v}))

/-- The ordinary category underlying the derived self-enrichment of the pair `q`, `r`. -/
abbrev DerivedUnderlying : Type _ :=
  @ForgetEnrichment (Ho) _ _ (Ho) (enrichment q r selfHomClassCompatibility)

variable (bijective : ∀ X Y : Ho,
  Function.Bijective (ordinaryPoint q r selfHomClassCompatibility (X := X) (Y := Y)))

/-- The bijection between ordinary morphisms and points given by bijective point maps. -/
abbrev pointEquivOfBijective (X Y : Ho) :
    (X ⟶ Y) ≃ (𝟙_ (Ho) ⟶ ((derived (V := PointedCGWH.{u, v}) q r
      selfHomClassCompatibility).obj (op X)).obj Y) :=
  Equiv.ofBijective _ (bijective X Y)

/-- The inverse of the ordinary point functor: the identity on objects, sending a point to its
unique ordinary preimage. -/
def underlyingInverseOfBijective : DerivedUnderlying q r ⥤ Ho := by
  let _ : EnrichedCategory (Ho) (Ho) := enrichment q r selfHomClassCompatibility
  exact
    { obj X := ForgetEnrichment.to (Ho) X
      map {X Y} g := (pointEquivOfBijective q r bijective (ForgetEnrichment.to (Ho) X)
        (ForgetEnrichment.to (Ho) Y)).symm (ForgetEnrichment.homTo (Ho) g)
      map_id X := by
        apply (pointEquivOfBijective q r bijective _ _).injective
        rw [Equiv.apply_symm_apply, ForgetEnrichment.homTo_id]
        exact (ordinaryPoint_id q r selfHomClassCompatibility _).symm
      map_comp {X Y Z} f g := by
        apply (pointEquivOfBijective q r bijective _ _).injective
        rw [Equiv.apply_symm_apply, ForgetEnrichment.homTo_comp, Equiv.ofBijective_apply,
          ← ordinaryPoint_comp, ← Equiv.ofBijective_apply _ (bijective _ _),
          ← Equiv.ofBijective_apply _ (bijective _ _), Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, Category.assoc] }

theorem underlyingInverseOfBijective_map {X Y : DerivedUnderlying q r} (g : X ⟶ Y) :
    (underlyingInverseOfBijective q r bijective).map g =
      (pointEquivOfBijective q r bijective X Y).symm
        (@ForgetEnrichment.homTo (Ho) (Ho) _ _ (enrichment q r selfHomClassCompatibility) X Y g) :=
  rfl

/-- Bijective point maps make the ordinary point functor an equivalence with the underlying
category of the derived self-enrichment, with identity unit and counit components. -/
def underlyingEquivalenceOfBijective : Ho ≌ DerivedUnderlying q r where
  functor := ordinaryPointFunctor q r selfHomClassCompatibility
  inverse := underlyingInverseOfBijective q r bijective
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {X Y} f ↦ by
    change f ≫ 𝟙 Y = 𝟙 X ≫ (pointEquivOfBijective q r bijective X Y).symm
      (pointEquivOfBijective q r bijective X Y f)
    rw [Category.comp_id, Category.id_comp, Equiv.symm_apply_apply])
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {X Y} g ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg
      (@ForgetEnrichment.homOf (Ho) (Ho) _ _ (enrichment q r selfHomClassCompatibility) X Y)
      ((pointEquivOfBijective q r bijective X Y).apply_symm_apply _))
  functor_unitIso_comp X :=
    (Category.comp_id _).trans ((ordinaryPointFunctor q r selfHomClassCompatibility).map_id X)

end Bijective

/-- The pointed homotopy category is equivalent to the ordinary category underlying the derived
self-enrichment of the actual pair. -/
def underlyingEquivalence :
    Ho ≌ DerivedUnderlying cofibrantReplacement.{u, v} fibrantReplacement :=
  underlyingEquivalenceOfBijective _ _ ordinaryPoint_bijective

/-- The pointed homotopy category is equivalent to the ordinary category underlying the derived
self-enrichment of the iterated/horn pair. -/
def hornUnderlyingEquivalence :
    Ho ≌ DerivedUnderlying iteratedCofibrantReplacement.{u, v} hornFibrantReplacement :=
  underlyingEquivalenceOfBijective _ _ hornOrdinaryPoint_bijective

theorem underlyingEquivalence_functor_map {X Y : Ho} (f : X ⟶ Y) :
    underlyingEquivalence.{u, v}.functor.map f =
      @ForgetEnrichment.homOf (Ho) (Ho) _ _
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) X Y
        (ordinaryPointEquiv X Y f) :=
  rfl

theorem underlyingEquivalence_inverse_map {X Y : DerivedUnderlying cofibrantReplacement.{u, v}
    fibrantReplacement} (g : X ⟶ Y) :
    underlyingEquivalence.{u, v}.inverse.map g = (ordinaryPointEquiv X Y).symm
      (@ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) X Y g) :=
  rfl

theorem underlyingEquivalence_unitIso_app (X : Ho) :
    underlyingEquivalence.{u, v}.unitIso.app X = Iso.refl X :=
  rfl

theorem underlyingEquivalence_counitIso_app
    (X : DerivedUnderlying cofibrantReplacement.{u, v} fibrantReplacement) :
    underlyingEquivalence.{u, v}.counitIso.app X = Iso.refl X :=
  rfl

theorem hornUnderlyingEquivalence_functor_map {X Y : Ho} (f : X ⟶ Y) :
    hornUnderlyingEquivalence.{u, v}.functor.map f =
      @ForgetEnrichment.homOf (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility) X Y (hornOrdinaryPointEquiv X Y f) :=
  congrArg (@ForgetEnrichment.homOf (Ho) (Ho) _ _
    (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility) X Y)
    (hornOrdinaryPointEquiv_apply f).symm

/-- The enriched comparison followed by its inverse is the identity on each Hom. -/
theorem hornChoiceMap_inverseMap (X Y : Ho) :
    hornChoiceMap.{u, v} X Y ≫ hornChoiceInverseMap X Y = 𝟙 _ := by
  rw [show hornChoiceInverseMap.{u, v} X Y = _ from replacementChoiceFunctor_reverse_map
    cofibrantReplacement fibrantReplacement selfHomClassCompatibility iteratedCofibrantReplacement
    hornFibrantReplacement X Y]
  exact NatTrans.congr_app (Iso.hom_inv_id_app (derivedChoiceIso cofibrantReplacement
    iteratedCofibrantReplacement fibrantReplacement hornFibrantReplacement
    selfHomClassCompatibility) (op X)) Y

/-- The inverse comparison followed by the enriched comparison is the identity on each Hom. -/
theorem hornChoiceInverseMap_map (X Y : Ho) :
    hornChoiceInverseMap.{u, v} X Y ≫ hornChoiceMap X Y = 𝟙 _ := by
  rw [show hornChoiceInverseMap.{u, v} X Y = _ from replacementChoiceFunctor_reverse_map
    cofibrantReplacement fibrantReplacement selfHomClassCompatibility iteratedCofibrantReplacement
    hornFibrantReplacement X Y]
  exact NatTrans.congr_app (Iso.inv_hom_id_app (derivedChoiceIso cofibrantReplacement
    iteratedCofibrantReplacement fibrantReplacement hornFibrantReplacement
    selfHomClassCompatibility) (op X)) Y

/-- The underlying categories of the two derived self-enrichments are equivalent through the
underlying functors of the enriched comparison and its exact inverse. -/
def hornUnderlyingCategoryEquivalence :
    DerivedUnderlying cofibrantReplacement.{u, v} fibrantReplacement ≌
      DerivedUnderlying iteratedCofibrantReplacement.{u, v} hornFibrantReplacement where
  functor := @EnrichedFunctor.forget (Ho) _ _ (Ho)
    (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) (Ho)
    (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
    hornChoiceFunctor
  inverse := @EnrichedFunctor.forget (Ho) _ _ (Ho)
    (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
    (Ho) (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
    hornChoiceInverse
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {X Y} g ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    let p : 𝟙_ (Ho) ⟶ ((derived (V := PointedCGWH.{u, v}) cofibrantReplacement fibrantReplacement
        selfHomClassCompatibility).obj (op X)).obj Y := @ForgetEnrichment.homTo (Ho) (Ho) _ _
      (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) X Y g
    have key : p = (p ≫ hornChoiceMap X Y) ≫ hornChoiceInverseMap X Y :=
      ((Category.comp_id p).symm.trans (congrArg (p ≫ ·) (hornChoiceMap_inverseMap X Y).symm)).trans
        (Category.assoc _ _ _).symm
    exact congrArg (@ForgetEnrichment.homOf (Ho) (Ho) _ _
      (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) X Y) key)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {X Y} g ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    let p : 𝟙_ (Ho) ⟶ ((derived (V := PointedCGWH.{u, v}) iteratedCofibrantReplacement
        hornFibrantReplacement selfHomClassCompatibility).obj (op X)).obj Y :=
      @ForgetEnrichment.homTo (Ho) (Ho) _ _ (enrichment iteratedCofibrantReplacement
        hornFibrantReplacement selfHomClassCompatibility) X Y g
    have key : (p ≫ hornChoiceInverseMap X Y) ≫ hornChoiceMap X Y = p :=
      ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) (hornChoiceInverseMap_map X Y))).trans
        (Category.comp_id p)
    exact congrArg (@ForgetEnrichment.homOf (Ho) (Ho) _ _ (enrichment iteratedCofibrantReplacement
      hornFibrantReplacement selfHomClassCompatibility) X Y) key)
  functor_unitIso_comp X :=
    (Category.comp_id _).trans
      ((@EnrichedFunctor.forget (Ho) _ _ (Ho)
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) (Ho)
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        hornChoiceFunctor).map_id X)

/-- The equivalence of the iterated/horn pair is the equivalence of the actual pair followed by
the underlying enriched comparison. -/
def hornUnderlyingEquivalence_functorIso :
    hornUnderlyingEquivalence.{u, v}.functor ≅
      underlyingEquivalence.functor ⋙ hornUnderlyingCategoryEquivalence.functor :=
  (ordinaryPointFunctor_choice cofibrantReplacement fibrantReplacement selfHomClassCompatibility
    iteratedCofibrantReplacement hornFibrantReplacement).symm

/-- The equivalence of the iterated/horn pair followed by the underlying inverse comparison is
the equivalence of the actual pair. -/
def hornUnderlyingEquivalence_functor_comp_inverseIso :
    hornUnderlyingEquivalence.{u, v}.functor ⋙ hornUnderlyingCategoryEquivalence.inverse ≅
      underlyingEquivalence.functor :=
  ordinaryPointFunctor_choice iteratedCofibrantReplacement hornFibrantReplacement
    selfHomClassCompatibility cofibrantReplacement fibrantReplacement

theorem hornUnderlyingEquivalence_inverse_map'
    {X Y : DerivedUnderlying iteratedCofibrantReplacement.{u, v} hornFibrantReplacement}
    (g : X ⟶ Y) :
    hornUnderlyingEquivalence.inverse.map g =
      (pointEquivOfBijective iteratedCofibrantReplacement hornFibrantReplacement
        hornOrdinaryPoint_bijective X Y).symm
        (@ForgetEnrichment.homTo (Ho) (Ho) _ _ (enrichment iteratedCofibrantReplacement
          hornFibrantReplacement selfHomClassCompatibility) X Y g) :=
  rfl

theorem hornUnderlyingCategoryEquivalence_inverse_map
    {X Y : DerivedUnderlying iteratedCofibrantReplacement.{u, v} hornFibrantReplacement}
    (g : X ⟶ Y) :
    hornUnderlyingCategoryEquivalence.inverse.map g =
      @ForgetEnrichment.homOf (Ho) (Ho) _ _
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) X Y
        (@ForgetEnrichment.homTo (Ho) (Ho) _ _ (enrichment iteratedCofibrantReplacement
          hornFibrantReplacement selfHomClassCompatibility) X Y g ≫ hornChoiceInverseMap X Y) :=
  rfl

/-- On points, the inverse of the actual equivalence after the inverse comparison is the inverse
of the iterated/horn equivalence. With the unfolding lemmas above, this is the literal equality of
the two inverse functors on every morphism of the underlying category of the iterated/horn
derived self-enrichment. -/
theorem ordinaryPointEquiv_symm_comp_inverse (X Y : Ho)
    (p : 𝟙_ (Ho) ⟶ ((derived (V := PointedCGWH.{u, v}) iteratedCofibrantReplacement
      hornFibrantReplacement selfHomClassCompatibility).obj (op X)).obj Y) :
    (ordinaryPointEquiv X Y).symm (p ≫ hornChoiceInverseMap X Y) =
      (pointEquivOfBijective iteratedCofibrantReplacement hornFibrantReplacement
        hornOrdinaryPoint_bijective X Y).symm p := by
  let E := pointEquivOfBijective iteratedCofibrantReplacement.{u, v} hornFibrantReplacement
    hornOrdinaryPoint_bijective X Y
  have hf : hornOrdinaryPointEquiv X Y (E.symm p) = p :=
    (hornOrdinaryPointEquiv_apply (E.symm p)).trans (E.apply_symm_apply p)
  have back := hornOrdinaryPointEquiv_comp_inverse (E.symm p)
  rw [hf] at back
  rw [Equiv.symm_apply_eq]
  exact back

/-- The inverse of the iterated/horn equivalence is isomorphic to the underlying inverse
comparison followed by the inverse of the actual equivalence. -/
def hornUnderlyingEquivalence_inverseIso :
    hornUnderlyingCategoryEquivalence.{u, v}.inverse ⋙ underlyingEquivalence.inverse ≅
      hornUnderlyingEquivalence.inverse :=
  Iso.isoInverseOfIsoFunctor (G := underlyingEquivalence.trans
    hornUnderlyingCategoryEquivalence) (G' := hornUnderlyingEquivalence)
    hornUnderlyingEquivalence_functorIso.symm

end PointedCGWH
