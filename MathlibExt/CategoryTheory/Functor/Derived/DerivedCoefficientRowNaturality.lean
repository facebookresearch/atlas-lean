/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeExactCoefficientModels

/-!
# Actual transformations of native derived coefficient rows

A morphism $a:S\to S'$ of original short complexes of coefficient functors
gives three native derived transformations. Their original composition squares
construct an actual natural map of derived coefficient-row functors.
Native derived transformation identity and composition give the corresponding
row laws.

For each specified relative replacement pair, the original evaluated morphism
$a_{\Phi'J}$ commutes with the two earned row-model isomorphisms and the actual
derived row transformation. No expected row-naturality or derived exactness is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA' vA' uC vC uC' vC' uD vD uD' vD' uE' vE'

namespace CategoryTheory.Functor

variable {C' : Type uC'} [Category.{vC'} C'] {D' : Type uD'} [Category.{vD'} D']
  {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  (L' : C' ⥤ D') (W' : MorphismProperty C') [L'.IsLocalization W']
  (S S' : ShortComplex (C' ⥤ E'))
  [S.X₁.HasRightDerivedFunctor W'] [S.X₂.HasRightDerivedFunctor W']
  [S.X₃.HasRightDerivedFunctor W']
  [S'.X₁.HasRightDerivedFunctor W'] [S'.X₂.HasRightDerivedFunctor W']
  [S'.X₃.HasRightDerivedFunctor W']

/-- **An original coefficient-row morphism gives its actual native derived row transformation.**
Its three components are the native derived maps of $a.\tau_1,a.\tau_2,a.\tau_3$.
The original short-complex squares and native derived composition prove both row squares,
and native naturality gives the transformation on the localized category.

Source: derived here. -/
def rightDerivedCoefficientRowNatTrans (a : S ⟶ S') :
    rightDerivedCoefficientRowFunctor L' W' S ⟶ rightDerivedCoefficientRowFunctor L' W' S' := by
  let R₁ := S.X₁.totalRightDerived L' W'
  let R₂ := S.X₂.totalRightDerived L' W'
  let R₃ := S.X₃.totalRightDerived L' W'
  let R'₁ := S'.X₁.totalRightDerived L' W'
  let R'₂ := S'.X₂.totalRightDerived L' W'
  let R'₃ := S'.X₃.totalRightDerived L' W'
  let α₁ := S.X₁.totalRightDerivedUnit L' W'
  let α₂ := S.X₂.totalRightDerivedUnit L' W'
  let α₃ := S.X₃.totalRightDerivedUnit L' W'
  let α'₁ := S'.X₁.totalRightDerivedUnit L' W'
  let α'₂ := S'.X₂.totalRightDerivedUnit L' W'
  let α'₃ := S'.X₃.totalRightDerivedUnit L' W'
  let δ₁ := rightDerivedNatTrans R₁ R'₁ α₁ α'₁ W' a.τ₁
  let δ₂ := rightDerivedNatTrans R₂ R'₂ α₂ α'₂ W' a.τ₂
  let δ₃ := rightDerivedNatTrans R₃ R'₃ α₃ α'₃ W' a.τ₃
  have hc₁₂ : δ₁ ≫ rightDerivedNatTrans R'₁ R'₂ α'₁ α'₂ W' S'.f =
      rightDerivedNatTrans R₁ R₂ α₁ α₂ W' S.f ≫ δ₂ := by
    rw [rightDerivedNatTrans_comp, rightDerivedNatTrans_comp, a.comm₁₂]
  have hc₂₃ : δ₂ ≫ rightDerivedNatTrans R'₂ R'₃ α'₂ α'₃ W' S'.g =
      rightDerivedNatTrans R₂ R₃ α₂ α₃ W' S.g ≫ δ₃ := by
    rw [rightDerivedNatTrans_comp, rightDerivedNatTrans_comp, a.comm₂₃]
  exact
    { app X := ShortComplex.homMk (δ₁.app X) (δ₂.app X) (δ₃.app X)
        (by simpa only [NatTrans.comp_app] using congrArg (fun m => m.app X) hc₁₂)
        (by simpa only [NatTrans.comp_app] using congrArg (fun m => m.app X) hc₂₃)
      naturality X Y f := by
        ext
        · exact δ₁.naturality f
        · exact δ₂.naturality f
        · exact δ₃.naturality f }

/-- **The identity original coefficient-row morphism gives the identity derived transformation.**
The three native derived identity laws retain the original coefficient-row identity.

Source: derived here. -/
theorem rightDerivedCoefficientRowNatTrans_id :
    rightDerivedCoefficientRowNatTrans L' W' S S (𝟙 S) =
      𝟙 (rightDerivedCoefficientRowFunctor L' W' S) := by
  ext X <;> simp [rightDerivedCoefficientRowNatTrans, rightDerivedNatTrans_id]

/-- **Original row-morphism composition gives composition of derived transformations.**
The native derived coefficient composition laws preserve the actual row-morphism composite.

Source: derived here. -/
theorem rightDerivedCoefficientRowNatTrans_comp (S'' : ShortComplex (C' ⥤ E'))
    [S''.X₁.HasRightDerivedFunctor W'] [S''.X₂.HasRightDerivedFunctor W']
    [S''.X₃.HasRightDerivedFunctor W'] (a : S ⟶ S') (b : S' ⟶ S'') :
    rightDerivedCoefficientRowNatTrans L' W' S S' a ≫
        rightDerivedCoefficientRowNatTrans L' W' S' S'' b =
      rightDerivedCoefficientRowNatTrans L' W' S S'' (a ≫ b) := by
  ext X <;> simp [rightDerivedCoefficientRowNatTrans, rightDerivedNatTrans_comp]

variable {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {W : MorphismProperty C} {W_A' : MorphismProperty A'} [W'.IsStableUnderComposition]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) [L.IsLocalization W]
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')

/-- **Original coefficient-row morphisms commute with the actual relative model isomorphisms.**
At the specified $u,v$, the evaluated original morphism $a_{\Phi'J}$ followed
by the target row model equals the source row model followed by the actual
derived row transformation at $B(LK)$. Each component is the original
coefficient-comparison characteristic, with all six isomorphisms earned structurally.

Source: derived here. -/
theorem relativeDerivedCoefficientRowModelIso_naturality (a : S ⟶ S')
    (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
    (h₁ : Φ'.Derives S.X₁) (h₂ : Φ'.Derives S.X₂) (h₃ : Φ'.Derives S.X₃)
    (h'₁ : Φ'.Derives S'.X₁) (h'₂ : Φ'.Derives S'.X₂) (h'₃ : Φ'.Derives S'.X₃)
    (J : A') {K I : C} (u : K ⟶ I) (hu : W u)
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v) :
    ((evaluation C' E').obj (Φ'.functor.obj J)).mapShortComplex.map a ≫
        (relativeDerivedCoefficientRowModelIso Γ L L' B ω S' Φ' h'₁ h'₂ h'₃ J u hu v hv).hom =
      (relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃ J u hu v hv).hom ≫
        (rightDerivedCoefficientRowNatTrans L' W' S S' a).app (B.obj (L.obj K)) := by
  ext
  · exact relativeTargetResolutionComparison_coefficient_naturality Γ L L' B ω
      S.X₁ S'.X₁ a.τ₁ u hu v hv
  · exact relativeTargetResolutionComparison_coefficient_naturality Γ L L' B ω
      S.X₂ S'.X₂ a.τ₂ u hu v hv
  · exact relativeTargetResolutionComparison_coefficient_naturality Γ L L' B ω
      S.X₃ S'.X₃ a.τ₃ u hu v hv

end CategoryTheory.Functor
