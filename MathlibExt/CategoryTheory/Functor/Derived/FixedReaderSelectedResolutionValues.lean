/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderFurtherReaderRecovery

/-!
# Actual selected native resolutions detect all fixed-reader model values

Choose one native target right resolution of each source adapted image. Equality
of the fixed-reader relative maps can be detected on those actual selected
resolutions; it is equivalent to the full native-resolution value test.

The selected data are original native resolutions, not a desired comparison
isomorphism or a reader-faithfulness premise. The source and target models earn
the required cancellation, and the adapted source image is essentially surjective.
No global K-injective existence is asserted.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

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
  (R : ∀ I : A, Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I)))

include h' in
/-- **One native target resolution per adapted source object detects the relative-map equality.**
The relative derived coefficients for $\mu,\nu$ agree iff their original model
values agree on the selected $R_I$. The resolution maps and structural witnesses
are original data; native adapted-image essential surjectivity supplies completeness.

Source: derived here. -/
theorem fixedReaderRelativeDerivedMap_eq_iff_selectedResolutionValues
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
        Φ h (T.totalRightDerivedUnit L W) =
      relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
        Φ h (T.totalRightDerivedUnit L W) ↔
      ∀ I : A, μ.app (Φ.functor.obj I) ≫ T'.map (R I).w =
        ν.app (Φ.functor.obj I) ≫ T'.map (R I).w := by
  constructor
  · intro heq I
    exact (fixedReaderRelativeDerivedMap_eq_iff_nativeResolutionValues
      Γ L L' B ω T T' H Φ h Φ' h' μ ν).1 heq I (R I)
  · intro hvalues
    let δμ := relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
      Φ h (T.totalRightDerivedUnit L W)
    let δν := relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
      Φ h (T.totalRightDerivedUnit L W)
    letI : (Φ.functor ⋙ L).EssSurj := Φ.essSurj_of_hasRightResolutions L
    have hi (I : A) : δμ.app (L.obj (Φ.functor.obj I)) =
        δν.app (L.obj (Φ.functor.obj I)) := by
      let u := 𝟙 (Φ.functor.obj I)
      let hu : W u := W.id_mem _
      let c := totalRightDerivedResolutionComparison T L W u hu
      letI : IsIso c :=
        isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h I u hu
      have hm := relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h μ
        u hu (R I).w (R I).hw
      have hn := relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h ν
        u hu (R I).w (R I).hw
      apply (cancel_epi (H.map c)).1
      exact hm.trans (by rw [hvalues I]; exact hn.symm)
    apply NatTrans.ext
    intro X
    let I := (Φ.functor ⋙ L).objPreimage X
    let e := (Φ.functor ⋙ L).objObjPreimageIso X
    apply (cancel_epi ((T.totalRightDerived L W ⋙ H).map e.hom)).1
    rw [δμ.naturality, δν.naturality, hi I]

include h' in
/-- **The selected original value equality is equivalent to equality on every native resolution.**
The two actual tests characterize the same original relative derived-map equality.
Thus no coherence or completeness outcome is supplied for the selected family.

Source: derived here. -/
theorem fixedReaderSelectedResolutionValues_eq_iff_allNativeValues
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    (∀ I : A, μ.app (Φ.functor.obj I) ≫ T'.map (R I).w =
      ν.app (Φ.functor.obj I) ≫ T'.map (R I).w) ↔
      ∀ (I : A) (S : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
        μ.app (Φ.functor.obj I) ≫ T'.map S.w = ν.app (Φ.functor.obj I) ≫ T'.map S.w := by
  exact (fixedReaderRelativeDerivedMap_eq_iff_selectedResolutionValues
    Γ L L' B ω T T' H Φ h Φ' h' R μ ν).symm.trans
      (fixedReaderRelativeDerivedMap_eq_iff_nativeResolutionValues
        Γ L L' B ω T T' H Φ h Φ' h' μ ν)

include h' in
/-- **Changing the actual selected native resolution family preserves the original equality test.**
Both selected families detect the original relative derived maps. Their actual
model maps may differ, while the coefficient equality criterion remains the same.

Source: derived here. -/
theorem fixedReaderSelectedResolutionValues_independentFamily
    (S : ∀ I : A, Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I)))
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    (∀ I : A, μ.app (Φ.functor.obj I) ≫ T'.map (R I).w =
      ν.app (Φ.functor.obj I) ≫ T'.map (R I).w) ↔
      ∀ I : A, μ.app (Φ.functor.obj I) ≫ T'.map (S I).w =
        ν.app (Φ.functor.obj I) ≫ T'.map (S I).w := by
  exact (fixedReaderRelativeDerivedMap_eq_iff_selectedResolutionValues
    Γ L L' B ω T T' H Φ h Φ' h' R μ ν).symm.trans
      (fixedReaderRelativeDerivedMap_eq_iff_selectedResolutionValues
        Γ L L' B ω T T' H Φ h Φ' h' S μ ν)

end CategoryTheory.Functor
