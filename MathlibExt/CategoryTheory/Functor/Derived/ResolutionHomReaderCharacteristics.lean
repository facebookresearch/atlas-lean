/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.HomCongr
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoiceCoefficientNaturality

/-!
# Ordinary Hom characteristics of native resolution readers

For an actual adapted weak replacement u : K → Φ(X), the published comparison
d_u : T(Φ(X)) → RT(L(K)) is an isomorphism earned from right derivability.
The ordinary Hom reader is exactly the existing native HomCongr with source
the identity and target asIso d_u. It sends f : Z → T(Φ(X)) to f;d_u.

These declarations give its evaluation, actual replacement-square, arbitrary
coefficient and actual choice characteristics. They construct no Hom
equivalence, right-derived functor or resolution-choice isomorphism.
All category object and morphism universes are independent. No additivity,
flatness, exactness or faithfulness of a reader functor is needed.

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

/-- **The actual ordinary Hom reader evaluates by the original comparison.**

**Hypotheses.** A,C,D,H are categories with independent object and morphism
universes. Φ is a right-derivability structure for W₁,W₂, L localizes W₂,
T has its native total right-derived functor and Φ derives T. Supply actual
X in A, u : K → Φ(X) in W₂, Z in H and f : Z → T(Φ(X)).

The native reader HomCongr(id_Z,asIso d_u) sends f to f;d_u, of type
Z → RT(L(K)). Its target Iso is earned, not supplied as an outcome.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_apply
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f =
      f ≫ totalRightDerivedResolutionComparison T L W₂ u hu := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  change (𝟙 Z) ≫ f ≫ totalRightDerivedResolutionComparison T L W₂ u hu = _
  rw [Category.id_comp]

/-- **An actual replacement square retains the ordinary Hom reader.**

**Hypotheses.** Use Φ,T,L,h and independent categories above. Supply actual
u : K → Φ(X), v : K' → Φ(Y) in W₂, a : K → K', g : Φ(X) → Φ(Y), and the
actual square u;g = a;v. For f : Z → T(Φ(X)), the v-reader of f;T(g) is the
u-reader of f followed by RT(L(a)), as a morphism Z → RT(L(K')).

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_naturality
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (a : K ⟶ K') (g : Φ.functor.obj X ⟶ Φ.functor.obj Y)
    (hSquare : u ≫ g = a ≫ v)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
    (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)) (f ≫ T.map g) =
      (Iso.refl Z).homCongr
          (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f ≫
        (T.totalRightDerived L W₂).map (L.map a) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  rw [totalRightDerivedResolutionHomReader_apply Φ T L h Y v hv,
    totalRightDerivedResolutionHomReader_apply Φ T L h X u hu]
  calc
    _ = f ≫ (T.map g ≫ totalRightDerivedResolutionComparison T L W₂ v hv) :=
      Category.assoc _ _ _
    _ = f ≫ (totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (T.totalRightDerived L W₂).map (L.map a)) := by
      rw [totalRightDerivedResolutionComparison_naturality T L W₂ u hu v hv a g hSquare]
    _ = (f ≫ totalRightDerivedResolutionComparison T L W₂ u hu) ≫
        (T.totalRightDerived L W₂).map (L.map a) := (Category.assoc _ _ _).symm

/-- **An arbitrary actual coefficient retains the ordinary Hom reader.**

**Hypotheses.** Use Φ,L and independent categories above, with native derived
functors of T,T' and actual derivability data h,h'. Supply θ : T ⇒ T',
actual u : K → Φ(X) in W₂ and f : Z → T(Φ(X)).
The T' reader of f;θ_Φ(X) equals the T reader of f followed by the native
derived coefficient δ_L(K), as a morphism Z → RT'(L(K)). θ need not be Iso.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_coefficient
    (T' : C ⥤ H) [T'.HasRightDerivedFunctor W₂]
    (h' : Φ.Derives T') (θ : T ⟶ T')
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' X u hu
    let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
      (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
    (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T' L W₂ u hu))
        (f ≫ θ.app (Φ.functor.obj X)) =
      (Iso.refl Z).homCongr
          (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f ≫
        δ.app (L.obj K) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T' L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' X u hu
  let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
    (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
  change (Iso.refl Z).homCongr
      (asIso (totalRightDerivedResolutionComparison T' L W₂ u hu))
      (f ≫ θ.app (Φ.functor.obj X)) =
    (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f ≫ δ.app (L.obj K)
  rw [totalRightDerivedResolutionHomReader_apply Φ T' L h' X u hu,
    totalRightDerivedResolutionHomReader_apply Φ T L h X u hu]
  calc
    _ = f ≫ (θ.app (Φ.functor.obj X) ≫
        totalRightDerivedResolutionComparison T' L W₂ u hu) := Category.assoc _ _ _
    _ = f ≫ (totalRightDerivedResolutionComparison T L W₂ u hu ≫ δ.app (L.obj K)) :=
      congrArg (fun a => f ≫ a)
        (totalRightDerivedResolutionComparison_coefficient_naturality T T' L θ u hu)
    _ = (f ≫ totalRightDerivedResolutionComparison T L W₂ u hu) ≫ δ.app (L.obj K) :=
      (Category.assoc _ _ _).symm

/-- **An actual canonical choice change preserves the ordinary Hom reader.**

**Hypotheses.** Use Φ,T,L,h and independent categories above. Supply actual
u : K → Φ(X) and v : K → Φ(Y) in W₂ and f : Z → T(Φ(X)).
Let χ be the existing canonical choice Iso from T(Φ(X)) to T(Φ(Y)).
The v-reader of f;χ.hom equals the u-reader of f, as a morphism Z → RT(L(K)).
χ is the existing computed choice, not a supplied expected comparison.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_choice
    (X Y : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
    (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ v hv))
        (f ≫ (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom) =
      (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  have hχ : (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom ≫
      totalRightDerivedResolutionComparison T L W₂ v hv =
      totalRightDerivedResolutionComparison T L W₂ u hu := by
    change (totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)).inv) ≫
        (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)).hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [totalRightDerivedResolutionHomReader_apply Φ T L h Y v hv,
    totalRightDerivedResolutionHomReader_apply Φ T L h X u hu]
  rw [Category.assoc, hχ]

end CategoryTheory.Functor
