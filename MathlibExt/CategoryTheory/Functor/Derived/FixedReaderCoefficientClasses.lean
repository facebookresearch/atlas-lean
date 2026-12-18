/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderNativeResolutionDetection
public import MathlibExt.CategoryTheory.Functor.Derived.RelativeCoefficientAdditive
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Original model coefficient classes recover the fixed-reader derived range

In a preadditive target category, original native target-resolution values and
relative derived coefficients are additive in the original coefficient map.
The actual native-resolution equality criterion identifies their kernels.
The native first isomorphism theorem therefore identifies the quotient by
the original model-value kernel with the range of relative derived coefficients.

No reader faithfulness, global K-injective existence, or expected recovery
isomorphism is assumed. The range and quotient are constructed from the two
actual additive homomorphisms, with all category universes independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')

/-- **The original native right-resolution model values form an actual additive homomorphism.**
Each component sends $\mu$ to $T'(R.w)\circ\mu_{\Phi I}$ for a native target
resolution of $\Gamma\Phi(I)$. Pointwise addition and preadditive composition
give the homomorphism; the reader is fixed and need not be faithful.

Source: derived here. -/
def fixedReaderModelValuesHom : (T ⋙ H ⟶ Γ.functor ⋙ T') →+
    (∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
      H.obj (T.obj (Φ.functor.obj I)) ⟶ T'.obj (Φ'.functor.obj R.X₁)) where
  toFun μ I R := μ.app (Φ.functor.obj I) ≫ T'.map R.w
  map_zero' := by funext I R; simp only [NatTrans.app_zero, CategoryTheory.Limits.zero_comp]
  map_add' μ ν := by funext I R; simp only [NatTrans.app_add, Preadditive.add_comp]

/-- **The actual fixed-reader relative derived coefficients form an additive homomorphism.**
The map sends an original coefficient $\mu$ to its native original-unit
relative descent. The existing zero and addition laws give the actual homomorphism.

Source: derived here. -/
def fixedReaderDerivedCoefficientHom : (T ⋙ H ⟶ Γ.functor ⋙ T') →+
    (T.totalRightDerived L W ⋙ H ⟶ B ⋙ T'.totalRightDerived L' W') where
  toFun μ := relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
    Φ h (T.totalRightDerivedUnit L W)
  map_zero' := relativeRightDerivedMap_zero Γ L L' B ω H
    (T.totalRightDerivedUnit L W) (T'.totalRightDerivedUnit L' W') Φ h
  map_add' μ ν := relativeRightDerivedMap_add Γ L L' B ω H
    (T.totalRightDerivedUnit L W) (T'.totalRightDerivedUnit L' W') Φ h μ ν

include h' in
/-- **Equality of actual derived coefficients is equality of original native-resolution values.**
The actual source adapted image and native target right resolutions make the
model-value family a complete equality test for the fixed-reader derived coefficients.
Neither raw original coefficient equality nor reader faithfulness is a premise.

Source: derived here. -/
theorem fixedReaderDerivedCoefficientHom_eq_iff_modelValues (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h μ =
        fixedReaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h ν ↔
      fixedReaderModelValuesHom Γ T T' H Φ Φ' μ =
        fixedReaderModelValuesHom Γ T T' H Φ Φ' ν := by
  change _ ↔ (fun I R => μ.app (Φ.functor.obj I) ≫ T'.map R.w) =
    (fun I R => ν.app (Φ.functor.obj I) ≫ T'.map R.w)
  rw [funext_iff]
  simp only [funext_iff]
  exact fixedReaderRelativeDerivedMap_eq_iff_nativeResolutionValues
    Γ L L' B ω T T' H Φ h Φ' h' μ ν

include h' in
/-- **The two actual coefficient homomorphisms have the same kernel.**
Vanishing of the relative derived coefficient is exactly vanishing of every
original native-resolution model value, by the equality test and actual zero laws.

Source: derived here. -/
theorem fixedReaderDerivedCoefficientHom_ker_eq_modelValues :
    (fixedReaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h).ker =
      (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker := by
  ext μ
  change _ = 0 ↔ _ = 0
  simpa only [map_zero] using
    (fixedReaderDerivedCoefficientHom_eq_iff_modelValues Γ L L' B ω T T' H Φ h Φ' h' μ 0)

/-- **The native quotient by original model-value vanishing recovers the actual derived range.**
The first isomorphism theorem applies to the actual derived coefficient
homomorphism; the proved kernel equality rewrites its quotient as the original
model-value quotient. The resulting additive equivalence is earned, not supplied.

Source: derived here. -/
def fixedReaderOriginalModelQuotientEquivDerivedRange :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker) ≃+
      (fixedReaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h).range := by
  rw [← fixedReaderDerivedCoefficientHom_ker_eq_modelValues Γ L L' B ω T T' H Φ h Φ' h']
  exact (fixedReaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h).quotientKerEquivRange

end CategoryTheory.Functor
