/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalUnits
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoiceTransport
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# Postreading the original native resolution transport

The published native resolution transport retains the actual localized source map
$Lf$. For any reader $P:E\to Z$, its image is the native transport for
$P\circ T$, with structural derivability earned from the original witness.
No exactness or Kan-extension preservation of $P$ is assumed.

The proof uses native uniqueness between the postread original right-derived
functor and the canonical right-derived functor of $P\circ T$. This is private
proof data, rather than another exported choice or comparison factory. The actual
original forward model maps determine the transport equation.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uC vC uD vD uE vE uZ vZ

namespace CategoryTheory.Functor

private def postreader_original_unit_iso
    {A C D E Z : Type*} [Category* A] [Category* C] [Category* D]
    [Category* E] [Category* Z] {W_A : MorphismProperty A} {W : MorphismProperty C}
    (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ E) (L : C ⥤ D) [L.IsLocalization W] (h : Φ.Derives T) (P : E ⥤ Z)
    [T.HasRightDerivedFunctor W] [(T ⋙ P).HasRightDerivedFunctor W] :
    T.totalRightDerived L W ⋙ P ≅ (T ⋙ P).totalRightDerived L W := by
  let R := T.totalRightDerived L W
  let RP := (T ⋙ P).totalRightDerived L W
  let α := T.totalRightDerivedUnit L W
  let αP := (T ⋙ P).totalRightDerivedUnit L W
  let αH := whiskerRight α P ≫ (Functor.associator L R P).hom
  letI : (R ⋙ P).IsRightDerivedFunctor αH W :=
    isRightDerivedFunctor_original_postreader (L := L) (H := P) (Φ := Φ) (h := h) (α := α)
  exact rightDerivedNatIso (R ⋙ P) RP αH αP W (Iso.refl (T ⋙ P))

private theorem postreader_original_forward_model
    {A C D E Z : Type*} [Category* A] [Category* C] [Category* D]
    [Category* E] [Category* Z] {W_A : MorphismProperty A} {W : MorphismProperty C}
    (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ E) (L : C ⥤ D) [L.IsLocalization W] (h : Φ.Derives T) (P : E ⥤ Z)
    [T.HasRightDerivedFunctor W] [(T ⋙ P).HasRightDerivedFunctor W]
    {K I : C} (u : K ⟶ I) (hu : W u) :
    P.map (totalRightDerivedResolutionComparison T L W u hu) ≫
        (postreader_original_unit_iso Φ T L h P).hom.app (L.obj K) =
      totalRightDerivedResolutionComparison (T ⋙ P) L W u hu := by
  let R := T.totalRightDerived L W
  let RP := (T ⋙ P).totalRightDerived L W
  let α := T.totalRightDerivedUnit L W
  let αP := (T ⋙ P).totalRightDerivedUnit L W
  let αH := whiskerRight α P ≫ (Functor.associator L R P).hom
  letI : (R ⋙ P).IsRightDerivedFunctor αH W :=
    isRightDerivedFunctor_original_postreader (L := L) (H := P) (Φ := Φ) (h := h) (α := α)
  let ε := postreader_original_unit_iso Φ T L h P
  have hε (X : C) : P.map (α.app X) ≫ ε.hom.app (L.obj X) = αP.app X := by
    simpa only [postreader_original_unit_iso, rightDerivedNatIso_hom, NatTrans.id_app,
      NatTrans.comp_app, whiskerRight_app, Functor.associator_hom_app,
      Category.comp_id, Category.id_comp] using
      (rightDerivedNatTrans_app (R ⋙ P) RP αH αP W (𝟙 (T ⋙ P)) X)
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  change P.map (α.app I ≫ R.map (inv (L.map u))) ≫ ε.hom.app (L.obj K) =
    αP.app I ≫ RP.map (inv (L.map u))
  calc
    _ = P.map (α.app I) ≫ (P.map (R.map (inv (L.map u))) ≫ ε.hom.app (L.obj K)) := by
      rw [P.map_comp, Category.assoc]
    _ = P.map (α.app I) ≫ (ε.hom.app (L.obj I) ≫ RP.map (inv (L.map u))) :=
      congrArg (fun m => P.map (α.app I) ≫ m) (ε.hom.naturality (inv (L.map u)))
    _ = _ := by rw [← Category.assoc, hε]

private theorem original_transport_forward_reader
    {A C D E : Type*} [Category* A] [Category* C] [Category* D] [Category* E]
    {W_A : MorphismProperty A} {W : MorphismProperty C}
    (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ E) [T.HasRightDerivedFunctor W] (L : C ⥤ D) [L.IsLocalization W]
    (h : Φ.Derives T) (I I' : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj I) (hu : W u)
    (u' : K' ⟶ Φ.functor.obj I') (hu' : W u') (f : K ⟶ K') :
    totalRightDerivedResolutionTransport Φ T L h I I' u hu u' hu' f ≫
        totalRightDerivedResolutionComparison T L W u' hu' =
      totalRightDerivedResolutionComparison T L W u hu ≫
        (T.totalRightDerived L W).map (L.map f) := by
  let c := totalRightDerivedResolutionComparison T L W u hu
  let c' := totalRightDerivedResolutionComparison T L W u' hu'
  let R := T.totalRightDerived L W
  letI : IsIso c' :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h I' u' hu'
  change ((c ≫ R.map (L.map f)) ≫ inv c') ≫ c' = c ≫ R.map (L.map f)
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
  {Z : Type uZ} [Category.{vZ} Z]
  {W_A : MorphismProperty A} {W : MorphismProperty C}

/-- **Every reader preserves the actual native original resolution transport.**
For original replacements $u,u'$ and literal source map $f$, the image under
$P:E\to Z$ of native transport equals native transport for $P\circ T$.
The postreader structural witness is earned from the original derivability witness;
native uniqueness and the original forward model equations prove the equality.

Source: derived here. -/
theorem totalRightDerivedResolutionTransport_map_postreader
    (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ E) (L : C ⥤ D) [L.IsLocalization W] (h : Φ.Derives T) (P : E ⥤ Z)
    (I I' : A) {K K' : C} (u : K ⟶ Φ.functor.obj I) (hu : W u)
    (u' : K' ⟶ Φ.functor.obj I') (hu' : W u') (f : K ⟶ K') :
    P.map (totalRightDerivedResolutionTransport Φ T L h I I' u hu u' hu' f) =
      totalRightDerivedResolutionTransport Φ (T ⋙ P) L (h.postcompose P)
        I I' u hu u' hu' f := by
  letI : T.HasPointwiseRightDerivedFunctor W := h.hasPointwiseRightDerivedFunctor
  letI : T.HasRightDerivedFunctor W := inferInstance
  let hP := h.postcompose P
  letI : (T ⋙ P).HasPointwiseRightDerivedFunctor W := hP.hasPointwiseRightDerivedFunctor
  letI : (T ⋙ P).HasRightDerivedFunctor W := inferInstance
  let R := T.totalRightDerived L W
  let RP := (T ⋙ P).totalRightDerived L W
  let ε := postreader_original_unit_iso Φ T L h P
  let c := totalRightDerivedResolutionComparison T L W u hu
  let c' := totalRightDerivedResolutionComparison T L W u' hu'
  let cP := totalRightDerivedResolutionComparison (T ⋙ P) L W u hu
  let cP' := totalRightDerivedResolutionComparison (T ⋙ P) L W u' hu'
  let t := totalRightDerivedResolutionTransport Φ T L h I I' u hu u' hu' f
  let tP := totalRightDerivedResolutionTransport Φ (T ⋙ P) L hP I I' u hu u' hu' f
  letI : IsIso cP' :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ (T ⋙ P) L hP I' u' hu'
  have huP : P.map c ≫ ε.hom.app (L.obj K) = cP :=
    postreader_original_forward_model Φ T L h P u hu
  have hvP : P.map c' ≫ ε.hom.app (L.obj K') = cP' :=
    postreader_original_forward_model Φ T L h P u' hu'
  have ht : t ≫ c' = c ≫ R.map (L.map f) :=
    original_transport_forward_reader Φ T L h I I' u hu u' hu' f
  have htP : tP ≫ cP' = cP ≫ RP.map (L.map f) :=
    original_transport_forward_reader Φ (T ⋙ P) L hP I I' u hu u' hu' f
  change P.map t = tP
  apply (cancel_mono cP').1
  calc
    _ = P.map t ≫ (P.map c' ≫ ε.hom.app (L.obj K')) := by rw [hvP]
    _ = P.map c ≫ (P.map (R.map (L.map f)) ≫ ε.hom.app (L.obj K')) := by
      simpa only [P.map_comp, Category.assoc] using congrArg
        (fun m => P.map m ≫ ε.hom.app (L.obj K')) ht
    _ = P.map c ≫ (ε.hom.app (L.obj K) ≫ RP.map (L.map f)) :=
      congrArg (fun m => P.map c ≫ m) (ε.hom.naturality (L.map f))
    _ = cP ≫ RP.map (L.map f) := by rw [← Category.assoc, huP]
    _ = _ := htP.symm

end CategoryTheory.Functor
