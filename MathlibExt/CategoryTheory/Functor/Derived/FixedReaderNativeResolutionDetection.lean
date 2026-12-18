/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderLocalizedTargetValues
public import Mathlib.CategoryTheory.Localization.Resolution
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Native original resolution values detect a fixed-reader relative map

For original coefficients $\mu,\nu:H\circ T\to T'\circ\Gamma$, their relative
derived maps agree exactly when their original model coefficients agree on the
native right resolutions of $\Gamma\Phi(I)$.

Target right resolutions are supplied by the given native structural derivability
data. The source adapted original unit and target forward model isomorphisms are
earned, and the source adapted image is essentially surjective after localization.
No global K-injective existence, reader faithfulness, or desired coefficient/map
equality is supplied as a comparison premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

private theorem natTrans_ext_on_original_adapted_image
    {A C D E : Type*} [Category* A] [Category* C] [Category* D] [Category* E]
    {W_A : MorphismProperty A} {W : MorphismProperty C}
    (Φ : LocalizerMorphism W_A W) [Φ.HasRightResolutions]
    (L : C ⥤ D) [L.IsLocalization W] {F G : D ⥤ E} (a b : F ⟶ G)
    (hab : ∀ I : A, a.app (L.obj (Φ.functor.obj I)) = b.app (L.obj (Φ.functor.obj I))) :
    a = b := by
  letI : (Φ.functor ⋙ L).EssSurj := Φ.essSurj_of_hasRightResolutions L
  ext X
  let I := (Φ.functor ⋙ L).objPreimage X
  let e := (Φ.functor ⋙ L).objObjPreimageIso X
  apply (cancel_epi (F.map e.hom)).1
  rw [a.naturality, b.naturality, hab I]

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')

include h' in
/-- **Original native target-resolution values detect equality of the fixed-reader relative maps.**
The two derived maps agree exactly when, for every source adapted $I$ and
every native target right resolution $R$ of $\Gamma\Phi(I)$,
$T'(R.w)\circ\mu_{\Phi I}=T'(R.w)\circ\nu_{\Phi I}$.
Actual source/target forward model isomorphisms and native essential surjectivity
prove both directions. No raw coefficient or reader faithfulness is assumed.

Source: derived here. -/
theorem fixedReaderRelativeDerivedMap_eq_iff_nativeResolutionValues
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
        Φ h (T.totalRightDerivedUnit L W) =
      relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
        Φ h (T.totalRightDerivedUnit L W) ↔
      ∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
        μ.app (Φ.functor.obj I) ≫ T'.map R.w =
          ν.app (Φ.functor.obj I) ≫ T'.map R.w := by
  let δμ := relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
    Φ h (T.totalRightDerivedUnit L W)
  let δν := relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
    Φ h (T.totalRightDerivedUnit L W)
  constructor
  · intro heq I R
    let u := 𝟙 (Φ.functor.obj I)
    let hu : W u := W.id_mem _
    let d := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') u hu R.w R.hw
    letI : IsIso d := isIso_relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') (Φ' := Φ') (h' := h') R.X₁ u hu R.w R.hw
    have hm := relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h μ u hu R.w R.hw
    have hn := relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h ν u hu R.w R.hw
    apply (cancel_mono d).1
    exact hm.symm.trans (by rw [heq]; exact hn)
  · intro hvalues
    apply natTrans_ext_on_original_adapted_image Φ L δμ δν
    intro I
    let R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I)) := Classical.arbitrary _
    let u := 𝟙 (Φ.functor.obj I)
    let hu : W u := W.id_mem _
    let c := totalRightDerivedResolutionComparison T L W u hu
    letI : IsIso c :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h I u hu
    have hm : H.map c ≫ δμ.app (L.obj (Φ.functor.obj I)) =
        (μ.app (Φ.functor.obj I) ≫ T'.map R.w) ≫
          relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
            (B := B) (ω := ω) (T' := T') u hu R.w R.hw :=
      relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h μ u hu R.w R.hw
    have hn := relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h ν u hu R.w R.hw
    apply (cancel_epi (H.map c)).1
    exact hm.trans (by rw [hvalues I R]; exact hn.symm)

end CategoryTheory.Functor
