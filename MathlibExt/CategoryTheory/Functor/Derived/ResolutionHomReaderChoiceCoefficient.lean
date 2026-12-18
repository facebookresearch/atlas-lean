/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionHomReaderTransport

/-!
# Mixed choice and coefficient characteristics of ordinary Hom readers

The existing adapted comparisons and native HomCongr read actual morphisms
through either a choice change or a coefficient transformation. Both orders
retain the same native derived coefficient map.

The equality of these actual readouts earns the original-coordinate choice
and coefficient square, including noninvertible coefficients. Finite two-step
choice and coefficient paths keep the stated morphism order. No parallel
choice Iso, Hom equivalence or right-derived functor is constructed.

Source: derived here.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

universe uA vA uC vC uD vD uH vH

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {H : Type uH} [Category.{vH} H]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
  (T : C ⥤ H) [T.HasRightDerivedFunctor W₂]
  (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)

/-- **Changing the actual choice before the coefficient retains the derived readout.**

**Hypotheses.** A,C,D,H have independent category worlds, Φ derives T,T',
L localizes W₂, and the native total derived functors exist. Supply actual
u : K → Φ(X), v : K → Φ(Y) in W₂, θ : T ⇒ T', and f : Z → T(Φ(X)).
The T' v-reader of (f;χ_T.hom);θ_Φ(Y) equals the T u-reader of f followed
by the native derived coefficient δ_L(K). θ need not be invertible.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_choice_coefficient
    (T' : C ⥤ H) [T'.HasRightDerivedFunctor W₂]
    (h' : Φ.Derives T') (θ : T ⟶ T')
    (X Y : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
    letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ v hv) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' Y v hv
    let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
      (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
    (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T' L W₂ v hv))
        ((f ≫ (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom) ≫
          θ.app (Φ.functor.obj Y)) =
      (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f ≫ δ.app (L.obj K) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' Y v hv
  rw [totalRightDerivedResolutionHomReader_coefficient Φ T L h T' h' θ Y v hv,
    totalRightDerivedResolutionHomReader_choice Φ T L h X Y u hu v hv]

/-- **Changing the coefficient before the actual choice gives the same readout.**

**Hypotheses.** Use the actual independent data above, including θ : T ⇒ T'
and both native choice Isos. The T' v-reader of (f;θ_Φ(X));χ_T'.hom is the
T u-reader of f followed by δ_L(K). All original maps are retained.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_coefficient_choice
    (T' : C ⥤ H) [T'.HasRightDerivedFunctor W₂]
    (h' : Φ.Derives T') (θ : T ⟶ T')
    (X Y : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ v hv) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' Y v hv
    let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
      (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
    (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T' L W₂ v hv))
        ((f ≫ θ.app (Φ.functor.obj X)) ≫
          (totalRightDerivedResolutionChoiceIso Φ T' L h' X Y u hu v hv).hom) =
      (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f ≫ δ.app (L.obj K) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' Y v hv
  rw [totalRightDerivedResolutionHomReader_choice Φ T' L h' X Y u hu v hv,
    totalRightDerivedResolutionHomReader_coefficient Φ T L h T' h' θ X u hu]

/-- **The ordinary reader earns the original choice/coefficient coordinate square.**

**Hypotheses.** Use actual Φ,T,T',L,h,h',u,v,θ and f : Z → T(Φ(X)) above.
The two original-coordinate maps (f;χ_T.hom);θ_Φ(Y) and
(f;θ_Φ(X));χ_T'.hom are equal in Hom(Z,T'(Φ(Y))). This follows from the
earned native Hom reader's injectivity; no faithfulness of an arbitrary
output functor is assumed.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_choice_coefficient_square
    (T' : C ⥤ H) [T'.HasRightDerivedFunctor W₂]
    (h' : Φ.Derives T') (θ : T ⟶ T')
    (X Y : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    (f ≫ (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom) ≫
        θ.app (Φ.functor.obj Y) =
      (f ≫ θ.app (Φ.functor.obj X)) ≫
        (totalRightDerivedResolutionChoiceIso Φ T' L h' X Y u hu v hv).hom := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' Y v hv
  apply ((Iso.refl Z).homCongr
    (asIso (totalRightDerivedResolutionComparison T' L W₂ v hv))).injective
  rw [totalRightDerivedResolutionHomReader_choice_coefficient Φ T L h T' h' θ X Y u hu v hv,
    totalRightDerivedResolutionHomReader_coefficient_choice Φ T L h T' h' θ X Y u hu v hv]

/-- **The existing point choice Iso is natural in every actual coefficient.**

**Hypotheses.** Use actual Φ,T,T',L,h,h',u,v,θ above, with θ arbitrary.
The coordinate equality θ_Φ(X);χ_T'.hom = χ_T.hom;θ_Φ(Y) holds.
It is earned from the actual comparisons and ordinary Hom reader, rather
than assumed as a new canonical-choice or coefficient factory.

Source: derived here. -/
theorem totalRightDerivedResolutionChoiceIso_hom_coefficient_naturality
    (T' : C ⥤ H) [T'.HasRightDerivedFunctor W₂]
    (h' : Φ.Derives T') (θ : T ⟶ T')
    (X Y : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v) :
    θ.app (Φ.functor.obj X) ≫
        (totalRightDerivedResolutionChoiceIso Φ T' L h' X Y u hu v hv).hom =
      (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom ≫
        θ.app (Φ.functor.obj Y) := by
  simpa only [Category.id_comp] using
    (totalRightDerivedResolutionHomReader_choice_coefficient_square Φ T L h T' h' θ
      X Y u hu v hv (T.obj (Φ.functor.obj X)) (𝟙 _)).symm

/-- **A two-step actual choice path has the original ordinary readout.**

**Hypotheses.** Use actual u : K → Φ(X), v : K → Φ(Y), w : K → Φ(Z₀)
in W₂ and f : Z → T(Φ(X)). Reading (f;χ_u,v.hom);χ_v,w.hom at w
equals reading f at u. The existing canonical choices and their actual
morphism order are retained.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_choice_path
    (X Y Z₀ : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (w : K ⟶ Φ.functor.obj Z₀) (hw : W₂ w)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ w hw) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Z₀ w hw
    (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ w hw))
        ((f ≫ (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom) ≫
          (totalRightDerivedResolutionChoiceIso Φ T L h Y Z₀ v hv w hw).hom) =
      (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ w hw) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Z₀ w hw
  rw [totalRightDerivedResolutionHomReader_choice Φ T L h Y Z₀ v hv w hw,
    totalRightDerivedResolutionHomReader_choice Φ T L h X Y u hu v hv]

/-- **Two actual coefficients have the native two-step ordinary readout.**

**Hypotheses.** Use native derived T,T',T'', actual Φ-derivability data and
actual θ : T ⇒ T', σ : T' ⇒ T''. For actual u : K → Φ(X) in W₂ and
f : Z → T(Φ(X)), the T'' reader of (f;θ_Φ(X));σ_Φ(X) equals the original
T reader followed by δ_θ,L(K);δ_σ,L(K), retaining both native maps.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_coefficient_path
    (T' T'' : C ⥤ H) [T'.HasRightDerivedFunctor W₂] [T''.HasRightDerivedFunctor W₂]
    (h' : Φ.Derives T') (h'' : Φ.Derives T'')
    (θ : T ⟶ T') (σ : T' ⟶ T'')
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T'' L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T'' L h'' X u hu
    let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
      (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
    let ε := rightDerivedNatTrans (T'.totalRightDerived L W₂) (T''.totalRightDerived L W₂)
      (T'.totalRightDerivedUnit L W₂) (T''.totalRightDerivedUnit L W₂) W₂ σ
    (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T'' L W₂ u hu))
        ((f ≫ θ.app (Φ.functor.obj X)) ≫ σ.app (Φ.functor.obj X)) =
      ((Iso.refl Z).homCongr
          (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f ≫
        δ.app (L.obj K)) ≫ ε.app (L.obj K) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T'' L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T'' L h'' X u hu
  rw [totalRightDerivedResolutionHomReader_coefficient Φ T' L h' T'' h'' σ X u hu,
    totalRightDerivedResolutionHomReader_coefficient Φ T L h T' h' θ X u hu]

end CategoryTheory.Functor
