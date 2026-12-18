/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexComparisonHomotopy
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionHomComplexReaders

/-!
# Original-unit Hom-complex readers on actual homotopy squares

Actual model maps may commute with the original right-derived computation
maps up to a supplied cochain homotopy. The original comparison isomorphisms
turn this actual square into the corresponding equality of native classes.

The same homotopy square retains precomposition and postcomposition in every
integer degree. These statements use the actual original model and derived
maps, rather than an assumed equality or isomorphism of their outputs.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

universe uA vA uC vC uD vD uB vB

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {B : Type uB} [Category.{vB} B] [Preadditive B]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
  (T : C ⥤ CochainComplex B ℤ) [T.HasRightDerivedFunctor W₂]
  (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)

/-- **An actual original-unit homotopy square retains its degree-zero class reader.**

**Hypotheses.** Let `A,C,D,B` have independent worlds with `B` preadditive.
Supply the original right-derivability and localization data, actual weak
replacements `u,v`, a base map `a : K ⟶ K'` and an actual coefficient-model
map `g : T(Φ(X)) ⟶ T(Φ(Y))`. Supply an actual cochain homotopy
`d_u ≫ RT(L(a)) ≃ g ≫ d_v` for the original computation maps.
The degree-zero class reader of `g` is the native class of the original
derived map `RT(L(a))`. The comparison isomorphisms are earned from right derivability.

Source: derived here. -/
theorem totalRightDerivedResolutionClassReader_of_homotopy_square
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (a : K ⟶ K')
    (g : T.obj (Φ.functor.obj X) ⟶ T.obj (Φ.functor.obj Y))
    (hs : Homotopy
      (totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (T.totalRightDerived L W₂).map (L.map a))
      (g ≫ totalRightDerivedResolutionComparison T L W₂ v hv)) :
    totalRightDerivedResolutionHomComplexClassReader Φ T L h X Y u hu v hv 0
        (CohomologyClass.mk (Cocycle.ofHom g)) =
      CohomologyClass.mk (Cocycle.ofHom ((T.totalRightDerived L W₂).map (L.map a))) := by
  let du := totalRightDerivedResolutionComparison T L W₂ u hu
  let dv := totalRightDerivedResolutionComparison T L W₂ v hv
  let r := (T.totalRightDerived L W₂).map (L.map a)
  letI : IsIso du :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso dv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  have hsq : Homotopy ((asIso du).hom ≫ r) (g ≫ (asIso dv).hom) := hs
  have hr : Homotopy ((asIso du).homCongr (asIso dv) g) r := by
    simpa only [Iso.homCongr, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp] using
      (hsq.compLeft (asIso du).inv).symm
  change CohomologyClass.transport (asIso du) (asIso dv) 0
    (CohomologyClass.mk (Cocycle.ofHom g)) = _
  rw [CohomologyClass.transport_mk_ofHom]
  exact CohomologyClass.mk_ofHom_eq_of_homotopy hr

/-- **An actual original-unit homotopy square retains the graded source action.**

**Hypotheses.** Use independent-world right-derived data and three actual
weak replacements `u,v,w`. Take a base map `a : K ⟶ K'`, an actual model
map `g : T(Φ(X)) ⟶ T(Φ(Y))`, a degree `n` cocycle `z : T(Φ(Y)) → T(Φ(Z))`
and an actual homotopy `d_u ≫ RT(L(a)) ≃ g ≫ d_v`.
The original class reader of `z.precomp g` is precomposition of the original
class reader of `z` by the actual derived map `RT(L(a))`.

Source: derived here. -/
theorem totalRightDerivedResolutionClassReader_precomp_homotopy_square
    (X Y Z : A) {K K' K'' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (w : K'' ⟶ Φ.functor.obj Z) (hw : W₂ w) (a : K ⟶ K')
    (g : T.obj (Φ.functor.obj X) ⟶ T.obj (Φ.functor.obj Y))
    (hs : Homotopy
      (totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (T.totalRightDerived L W₂).map (L.map a))
      (g ≫ totalRightDerivedResolutionComparison T L W₂ v hv)) {n : ℤ}
    (z : Cocycle (T.obj (Φ.functor.obj Y)) (T.obj (Φ.functor.obj Z)) n) :
    totalRightDerivedResolutionHomComplexClassReader Φ T L h X Z u hu w hw n
        (CohomologyClass.mk (z.precomp g)) =
      CohomologyClass.precomp ((T.totalRightDerived L W₂).map (L.map a)) n
        (totalRightDerivedResolutionHomComplexClassReader Φ T L h Y Z v hv w hw n
          (CohomologyClass.mk z)) := by
  let du := totalRightDerivedResolutionComparison T L W₂ u hu
  let dv := totalRightDerivedResolutionComparison T L W₂ v hv
  let dw := totalRightDerivedResolutionComparison T L W₂ w hw
  let r := (T.totalRightDerived L W₂).map (L.map a)
  letI : IsIso du :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso dv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  letI : IsIso dw :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Z w hw
  have hsq : Homotopy ((asIso du).hom ≫ r) (g ≫ (asIso dv).hom) := hs
  have hi : Homotopy ((asIso du).inv ≫ g) (r ≫ (asIso dv).inv) := by
    simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp] using
      ((hsq.compLeft (asIso du).inv).compRight (asIso dv).inv).symm
  change CohomologyClass.transport (asIso du) (asIso dw) n
      (CohomologyClass.mk (z.precomp g)) =
    CohomologyClass.precomp r n
      (CohomologyClass.transport (asIso dv) (asIso dw) n (CohomologyClass.mk z))
  rw [CohomologyClass.transport_eq_actions, CohomologyClass.transport_eq_actions,
    ← CohomologyClass.precomp_mk, ← CohomologyClass.precomp_comp,
    ← CohomologyClass.precomp_postcomp, ← CohomologyClass.precomp_comp]
  apply congrArg (CohomologyClass.postcomp (asIso dw).hom n)
  exact congrArg (fun f => f (CohomologyClass.mk z))
    (CohomologyClass.precomp_eq_of_homotopy (M := T.obj (Φ.functor.obj Z)) hi n)

/-- **An actual original-unit homotopy square retains the graded target action.**

**Hypotheses.** Use independent-world right-derived data and three actual
weak replacements `u,v,w`. Take a base map `a : K ⟶ K'`, an actual model
map `g : T(Φ(X)) ⟶ T(Φ(Y))`, a degree `n` cocycle `z : T(Φ(Z)) → T(Φ(X))`,
and an actual homotopy `d_u ≫ RT(L(a)) ≃ g ≫ d_v`.
The original class reader of `z.postcomp g` is postcomposition of the
original class reader of `z` by the actual derived map `RT(L(a))`.

Source: derived here. -/
theorem totalRightDerivedResolutionClassReader_postcomp_homotopy_square
    (X Y Z : A) {K K' K'' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (w : K'' ⟶ Φ.functor.obj Z) (hw : W₂ w) (a : K ⟶ K')
    (g : T.obj (Φ.functor.obj X) ⟶ T.obj (Φ.functor.obj Y))
    (hs : Homotopy
      (totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (T.totalRightDerived L W₂).map (L.map a))
      (g ≫ totalRightDerivedResolutionComparison T L W₂ v hv)) {n : ℤ}
    (z : Cocycle (T.obj (Φ.functor.obj Z)) (T.obj (Φ.functor.obj X)) n) :
    totalRightDerivedResolutionHomComplexClassReader Φ T L h Z Y w hw v hv n
        (CohomologyClass.mk (z.postcomp g)) =
      CohomologyClass.postcomp ((T.totalRightDerived L W₂).map (L.map a)) n
        (totalRightDerivedResolutionHomComplexClassReader Φ T L h Z X w hw u hu n
          (CohomologyClass.mk z)) := by
  let du := totalRightDerivedResolutionComparison T L W₂ u hu
  let dv := totalRightDerivedResolutionComparison T L W₂ v hv
  let dw := totalRightDerivedResolutionComparison T L W₂ w hw
  let r := (T.totalRightDerived L W₂).map (L.map a)
  letI : IsIso du :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso dv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  letI : IsIso dw :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Z w hw
  change CohomologyClass.transport (asIso dw) (asIso dv) n
      (CohomologyClass.mk (z.postcomp g)) =
    CohomologyClass.postcomp r n
      (CohomologyClass.transport (asIso dw) (asIso du) n (CohomologyClass.mk z))
  rw [CohomologyClass.transport_eq_actions, CohomologyClass.transport_eq_actions,
    ← CohomologyClass.postcomp_mk, ← CohomologyClass.precomp_postcomp,
    ← CohomologyClass.postcomp_comp, ← CohomologyClass.postcomp_comp]
  exact congrArg (fun f => f (CohomologyClass.precomp (asIso dw).inv n (CohomologyClass.mk z)))
    (CohomologyClass.postcomp_eq_of_homotopy
      (K := (T.totalRightDerived L W₂).obj (L.obj K'')) hs.symm n)

end CategoryTheory.Functor
