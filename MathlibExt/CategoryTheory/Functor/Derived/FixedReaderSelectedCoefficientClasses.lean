/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderCoefficientClasses
public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderSelectedResolutionValues

/-!
# Original coefficient classes from an actual selected resolution family

Choosing one native target right resolution for each source adapted object
gives an actual additive model-value homomorphism. The selected original
resolution equality test identifies its kernel with the actual derived
coefficient kernel. The native quotient-to-range equivalence therefore uses
that selected original family without a completeness or expected-isomorphism premise.

Different actual selected families have equal coefficient kernels, because
both detect the original fixed-reader relative maps. No reader faithfulness,
global K-injective existence or new choice factory is assumed.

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
  (R : ∀ I : A, Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I)))

/-- **The selected original native resolutions give an actual additive coefficient map.**
Its value at $I$ is $T'((R I).w)\circ\mu_{\Phi I}$. The original map and
selected resolution data remain explicit, and preadditive composition proves additivity.

Source: derived here. -/
def fixedReaderSelectedModelValuesHom : (T ⋙ H ⟶ Γ.functor ⋙ T') →+
    (∀ I : A, H.obj (T.obj (Φ.functor.obj I)) ⟶ T'.obj (Φ'.functor.obj (R I).X₁)) where
  toFun μ I := μ.app (Φ.functor.obj I) ≫ T'.map (R I).w
  map_zero' := by funext I; simp only [NatTrans.app_zero, CategoryTheory.Limits.zero_comp]
  map_add' μ ν := by funext I; simp only [NatTrans.app_add, Preadditive.add_comp]

include h' in
/-- **The selected original model-value kernel is the actual derived coefficient kernel.**
The selected native-resolution equality criterion at zero identifies the two
actual additive homomorphism kernels. Completeness is earned from the original
adapted models and native essential surjectivity, not supplied for the family.

Source: derived here. -/
theorem fixedReaderSelectedModelValues_ker_eq_derived :
    (fixedReaderSelectedModelValuesHom Γ T T' H Φ Φ' R).ker =
      (fixedReaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h).ker := by
  ext μ
  change _ = 0 ↔ _ = 0
  have heq := fixedReaderRelativeDerivedMap_eq_iff_selectedResolutionValues
    Γ L L' B ω T T' H Φ h Φ' h' R μ 0
  constructor
  · intro hv
    apply heq.2
    intro I
    have hi := congrArg (fun values => values I) hv
    simpa only [NatTrans.app_zero, CategoryTheory.Limits.zero_comp] using hi
  · intro hd
    have hi := heq.1 (by simpa only [map_zero] using hd)
    funext I
    simpa only [NatTrans.app_zero, CategoryTheory.Limits.zero_comp] using hi I

include h' in
/-- **Changing the actual selected native resolutions preserves the coefficient kernel.**
Both selected families recover the same original fixed-reader derived coefficient
kernel. Their resolution objects and maps may differ, while the original coefficient
class relation remains equal.

Source: derived here. -/
theorem fixedReaderSelectedModelValues_ker_independentFamily
    (S : ∀ I : A, Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))) :
    (fixedReaderSelectedModelValuesHom Γ T T' H Φ Φ' R).ker =
      (fixedReaderSelectedModelValuesHom Γ T T' H Φ Φ' S).ker := by
  exact (fixedReaderSelectedModelValues_ker_eq_derived Γ L L' B ω T T' H Φ h Φ' h' R).trans
    (fixedReaderSelectedModelValues_ker_eq_derived Γ L L' B ω T T' H Φ h Φ' h' S).symm

/-- **The selected original model-value quotient recovers the actual relative derived range.**
Native kernel equality and the first isomorphism theorem give the additive
equivalence from the selected original coefficient quotient. No expected range
equivalence, reader faithfulness or resolution-family completeness is assumed.

Source: derived here. -/
def fixedReaderSelectedModelQuotientEquivDerivedRange :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderSelectedModelValuesHom Γ T T' H Φ Φ' R).ker) ≃+
      (fixedReaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h).range := by
  rw [fixedReaderSelectedModelValues_ker_eq_derived Γ L L' B ω T T' H Φ h Φ' h' R]
  exact (fixedReaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h).quotientKerEquivRange

end CategoryTheory.Functor
