/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionHomReaderCharacteristics

/-!
# Inverse, variance and transport of actual ordinary Hom readers

The native HomCongr reader at an adapted replacement has an explicit inverse
through the same original comparison. It respects the ordinary Hom source
variable and actual canonical choice changes.

Transporting the existing selected-model map through both endpoint comparisons
recovers the original native derived map. The corresponding localized actual
map and canonical choice characteristics retain their original maps and units.

An arbitrary output functor transports this ordinary Hom calculation through
its mapped Isos. No assertion that it preserves derived functors, kernels,
additivity, exactness or faithfulness is needed.

Source: derived here.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

universe uA vA uC vC uD vD uH vH uE vE

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {H : Type uH} [Category.{vH} H]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
  (T : C ⥤ H) [T.HasRightDerivedFunctor W₂]
  (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)

/-- **The inverse ordinary reader uses the inverse original comparison.**

**Hypotheses.** A,C,D,H have independent category worlds, Φ derives T,
L localizes W₂, T has its native total derived functor, and actual
u : K → Φ(X) belongs to W₂. For g : Z → RT(L(K)), the inverse of
HomCongr(id_Z,asIso d_u) sends g to g;d_u⁻¹ in Hom(Z,T(Φ(X))).

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_symm_apply
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (Z : H) (g : Z ⟶ (T.totalRightDerived L W₂).obj (L.obj K)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    ((Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))).symm g =
      g ≫ inv (totalRightDerivedResolutionComparison T L W₂ u hu) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  change (𝟙 Z) ≫ g ≫ inv (totalRightDerivedResolutionComparison T L W₂ u hu) = _
  rw [Category.id_comp]

/-- **The actual native inverse reconstructs every ordinary derived morphism.**

**Hypotheses.** Use actual Φ,T,L,h,X,u,Z above. For any g : Z → RT(L(K)),
the ordinary reader of g;d_u⁻¹ is g. This is the existing Hom equivalence's
evaluation characteristic, with an earned adapted comparison.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_reconstruct
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (Z : H) (g : Z ⟶ (T.totalRightDerived L W₂).obj (L.obj K)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    (Iso.refl Z).homCongr (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))
        (g ≫ inv (totalRightDerivedResolutionComparison T L W₂ u hu)) = g := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  rw [totalRightDerivedResolutionHomReader_apply Φ T L h X u hu,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **An ordinary reader equation has the exact original-coordinate solution.**

**Hypotheses.** Use the actual adapted comparison above, with
f : Z → T(Φ(X)) and g : Z → RT(L(K)). The reader of f equals g exactly
when f = g;d_u⁻¹. No candidate reader Iso or faithfulness assumption is input.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_eq_iff
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X))
    (g : Z ⟶ (T.totalRightDerived L W₂).obj (L.obj K)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    (Iso.refl Z).homCongr (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f = g ↔
      f = g ≫ inv (totalRightDerivedResolutionComparison T L W₂ u hu) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  constructor
  · intro hf
    have h' := congrArg
      (((Iso.refl Z).homCongr (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))).symm)
      hf
    rw [Equiv.symm_apply_apply,
      totalRightDerivedResolutionHomReader_symm_apply Φ T L h X u hu] at h'
    exact h'
  · intro hf
    rw [hf]
    exact totalRightDerivedResolutionHomReader_reconstruct Φ T L h X u hu Z g

/-- **The ordinary Hom source variable is retained.**

**Hypotheses.** Use actual Φ,T,L,h,X,u and arbitrary Z',Z in H.
For a : Z' → Z and f : Z → T(Φ(X)), the reader of a;f is a followed by
the reader of f. No additivity or exactness is assumed.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_precompose
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (Z' Z : H) (a : Z' ⟶ Z) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    (Iso.refl Z').homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) (a ≫ f) =
      a ≫ (Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  rw [totalRightDerivedResolutionHomReader_apply Φ T L h X u hu,
    totalRightDerivedResolutionHomReader_apply Φ T L h X u hu, Category.assoc]

/-- **The two-endpoint Hom transport recovers the original derived source map.**

**Hypotheses.** Use actual u : K → Φ(X), v : K' → Φ(Y) in W₂ and a : K → K'.
The existing resolution transport t_a : T(Φ(X)) → T(Φ(Y)), transported
by HomCongr(asIso d_u,asIso d_v), equals RT(L(a)). Both endpoint Isos are
earned and t_a is the existing actual selected-model map.

Source: derived here. -/
theorem totalRightDerivedResolutionTransport_homCongr
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (a : K ⟶ K') :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
    (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ v hv))
        (totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv a) =
      (T.totalRightDerived L W₂).map (L.map a) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  change (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)).inv ≫
      ((asIso (totalRightDerivedResolutionComparison T L W₂ u hu)).hom ≫
        (T.totalRightDerived L W₂).map (L.map a) ≫
          (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)).inv) ≫
      (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **An actual localized model square has the same two-endpoint characteristic.**

**Hypotheses.** Use actual u,v,a above and an actual g : Φ(X) → Φ(Y) with
L(u);L(g) = L(a);L(v). The HomCongr image of T(g) equals RT(L(a)).
The premise is the original localized square, not a desired derived-map equality.

Source: derived here. -/
theorem totalRightDerivedResolutionMap_homCongr_of_localized_square
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (a : K ⟶ K')
    (g : Φ.functor.obj X ⟶ Φ.functor.obj Y)
    (hSquare : L.map u ≫ L.map g = L.map a ≫ L.map v) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
    (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)) (T.map g) =
      (T.totalRightDerived L W₂).map (L.map a) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  rw [← totalRightDerivedResolutionTransport_eq_map_of_localized_square
    Φ T L h X Y u hu v hv a g hSquare]
  exact totalRightDerivedResolutionTransport_homCongr Φ T L h X Y u hu v hv a

/-- **The native Hom transport of an actual choice is the identity derived morphism.**

**Hypotheses.** Use actual u : K → Φ(X), v : K → Φ(Y) in W₂ and their existing
choice Iso χ. HomCongr(asIso d_u,asIso d_v) sends χ.hom to id_RT(L(K)).
The choice is retained through its original native comparisons.

Source: derived here. -/
theorem totalRightDerivedResolutionChoiceIso_homCongr
    (X Y : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
    (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ v hv))
        (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom = 𝟙 _ := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  change (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)).inv ≫
      ((asIso (totalRightDerivedResolutionComparison T L W₂ u hu)).hom ≫
        (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)).inv) ≫
      (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Inverse reading across an actual choice recovers the original choice map.**

**Hypotheses.** Use actual u,v,χ above and f : Z → T(Φ(X)).
Reading f at u and applying the inverse v-reader returns f;χ.hom.
No separately selected Hom equivalence is constructed.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_choice_inverse
    (X Y : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
    ((Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ v hv))).symm
        ((Iso.refl Z).homCongr
          (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f) =
      f ≫ (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  apply ((Iso.refl Z).homCongr
    (asIso (totalRightDerivedResolutionComparison T L W₂ v hv))).injective
  rw [Equiv.apply_symm_apply,
    totalRightDerivedResolutionHomReader_choice Φ T L h X Y u hu v hv]

/-- **Any output functor retains the ordinary reader through its mapped actual Iso.**

**Hypotheses.** E is an arbitrary functor H → H' between independently
universal categories. Use actual Φ,T,L,h,u and f : Z → T(Φ(X)).
E(reader_u f) equals HomCongr(id_E(Z),E(asIso d_u))(E(f)).
No additivity, flatness, exactness, faithfulness or Kan preservation of E is needed.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_map
    {H' : Type uE} [Category.{vE} H'] (E : H ⥤ H')
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    E.map ((Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f) =
      (Iso.refl (E.obj Z)).homCongr
        (E.mapIso (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))) (E.map f) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  simpa using E.map_homCongr (Iso.refl Z)
    (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f

end CategoryTheory.Functor
