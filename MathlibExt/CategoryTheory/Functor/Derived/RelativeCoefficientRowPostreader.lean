/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeNativeCoefficientRowTransport
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionTransportPostreader
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Postread original coefficient-row refinements

The native postreader transport law applies to the three coefficients of an
original short complex. Applying an additive reader $P$ to the actual row map
equals the native row transport for the postread coefficient short complex.
The literal combined replacements and localized source morphism remain fixed.

This map coherence requires no finite exactness or flatness of $P$. Exactness
of the mapped rows is a separate property, with explicit finite exactness
assumptions in the exact-reader API and a genuine nonflat counterexample.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA' vA' uC vC uC' vC' uD' vD' uE' vE' uZ vZ

namespace CategoryTheory.Functor

variable {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D' : Type uD'} [Category.{vD'} D']
  {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
  {W : MorphismProperty C} {W' : MorphismProperty C'} {W_A' : MorphismProperty A'}
  [W'.IsStableUnderComposition]
  (Γ : LocalizerMorphism W W') (L' : C' ⥤ D') [L'.IsLocalization W']
  (S : ShortComplex (C' ⥤ E'))
  [S.X₁.HasRightDerivedFunctor W'] [S.X₂.HasRightDerivedFunctor W']
  [S.X₃.HasRightDerivedFunctor W']
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
  (h₁ : Φ'.Derives S.X₁) (h₂ : Φ'.Derives S.X₂) (h₃ : Φ'.Derives S.X₃)
  (P : E' ⥤ Z) [P.Additive]
  [(S.X₁ ⋙ P).HasRightDerivedFunctor W'] [(S.X₂ ⋙ P).HasRightDerivedFunctor W']
  [(S.X₃ ⋙ P).HasRightDerivedFunctor W']

/-- **Postreading preserves the actual native original coefficient-row refinement map.**
For the specified replacements and $f:K\to K'$, the image of the original
row transport under $P$ equals the native transport for $P\circ S$.
The three postreader structural witnesses are earned from the original witnesses,
and native transport coherence proves the equality componentwise.
Existence of the six native total derived coefficient functors is retained explicitly.

Source: derived here. -/
theorem relativeNativeCoefficientRowTransport_map_postreader
    {K K' I I' : C} (J J' : A')
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v') (f : K ⟶ K') :
    P.mapShortComplex.map (relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
        J J' u hu u' hu' v hv v' hv' f) =
      relativeNativeCoefficientRowTransport Γ L'
        (S.map ((whiskeringRight C' E' Z).obj P)) Φ'
        (h₁.postcompose P) (h₂.postcompose P) (h₃.postcompose P)
        J J' u hu u' hu' v hv v' hv' f := by
  ext
  · exact totalRightDerivedResolutionTransport_map_postreader Φ' S.X₁ L' h₁ P
      J J' (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
      (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map f)
  · exact totalRightDerivedResolutionTransport_map_postreader Φ' S.X₂ L' h₂ P
      J J' (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
      (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map f)
  · exact totalRightDerivedResolutionTransport_map_postreader Φ' S.X₃ L' h₃ P
      J J' (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
      (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map f)

end CategoryTheory.Functor
