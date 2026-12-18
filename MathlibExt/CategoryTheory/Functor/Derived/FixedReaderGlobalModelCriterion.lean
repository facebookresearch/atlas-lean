/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderNativeResolutionDetection

/-!
# Global fixed-reader criteria on actual original resolution models

For any further reader $P:E'\to Z$, the whole postread relative derived map
is invertible exactly when its original model coefficient is invertible after
$P$ on every native target right resolution of the source adapted image.

Native essential surjectivity of that image detects global invertibility.
The original source and target forward models are earned isomorphisms, so the
point criterion retains precisely $P(T'(R.w)\circ\mu_{\Phi I})$.
No reader exactness, faithfulness or expected comparison isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE' uZ vZ

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {Z : Type uZ} [Category.{vZ} Z]
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')
  (μ : T ⋙ H ⟶ Γ.functor ⋙ T')

include h' in
/-- **Every further reader detects the relative-map obstruction on original resolution values.**
For $P:E'\to Z$, the natural map $P\delta_\mu$ is an isomorphism iff
every $P(T'(R.w)\circ\mu_{\Phi I})$ is an isomorphism for the native target
right resolutions $R$ of $\Gamma\Phi(I)$. The source adapted image is
essentially surjective after localization, and actual original model isomorphisms
give the pointwise criterion. The conclusion is not a reader-preservation premise.

Source: derived here. -/
theorem fixedReaderRelativeDerivedMap_isIso_iff_nativeResolutionValues (P : E' ⥤ Z) :
    IsIso (whiskerRight (relativeRightDerivedMap Γ L L' B ω H
      (T'.totalRightDerivedUnit L' W') μ Φ h (T.totalRightDerivedUnit L W)) P) ↔
      ∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
        IsIso (P.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w)) := by
  let δ := relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
    Φ h (T.totalRightDerivedUnit L W)
  have hglobal : IsIso (whiskerRight δ P) ↔
      ∀ I : A, IsIso (P.map (δ.app (L.obj (Φ.functor.obj I)))) := by
    simpa only [whiskerRight_app] using
      (Φ.isIso_iff_of_hasRightResolutions L (whiskerRight δ P))
  rw [hglobal]
  constructor
  · intro hg I R
    let u := 𝟙 (Φ.functor.obj I)
    let hu : W u := W.id_mem _
    exact (relativeRightDerivedMap_resolution_reader_isIso_iff Γ L L' B ω T T' H Φ h μ
      Φ' h' I R.X₁ u hu R.w R.hw P).1 (hg I)
  · intro hm I
    let R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I)) := Classical.arbitrary _
    let u := 𝟙 (Φ.functor.obj I)
    let hu : W u := W.id_mem _
    exact (relativeRightDerivedMap_resolution_reader_isIso_iff Γ L L' B ω T T' H Φ h μ
      Φ' h' I R.X₁ u hu R.w R.hw P).2 (hm I R)

end CategoryTheory.Functor
