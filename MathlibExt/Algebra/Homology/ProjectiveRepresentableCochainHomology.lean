/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RepresentedFunctorCohomology
public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Projective
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Projective generators and unbounded represented cohomology

For a projective object `P`, the representable additive functor `Hom(P, -)`
preserves homology: it preserves kernels because it is representable and
epimorphisms because `P` is projective. The existing homology comparison therefore
identifies single-source cohomology classes with morphisms into the homology of
the original complex.

This comparison is natural in the unbounded target and in projective generators.
Quasi-isomorphisms induce isomorphisms of all these class groups. If `P` is also
a separator, the converse holds. There is no bound on the complex and no
preservation hypothesis on the caller's representable functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.DerivedCoyoneda

open CochainComplex HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A projective representable preserves homology by the native kernel and
epimorphism criterion. -/
instance projectiveRepresentable_preservesHomology (P : C) [Projective P] :
    (preadditiveCoyoneda.obj (op P)).PreservesHomology := by
  letI : (preadditiveCoyoneda.obj (op P)).PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj P).1
      inferInstance
  exact Functor.preservesHomology_of_preservesEpis_and_kernels
    (preadditiveCoyoneda.obj (op P))

/-- Projective single-source classes are morphisms into native homology. -/
def projectiveSingleClassNatIsoHomology (P : C) [Projective P] (n : ℤ) :
    singleCohomologyClassFunctor P n ≅
      HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙
        preadditiveCoyoneda.obj (op P) :=
  (singleCohomologyNatIso P n).symm ≪≫
    HomologicalComplex.mapHomologyFunctorIso n (preadditiveCoyoneda.obj (op P))

/-- The projective comparison is natural in a morphism of projective generators. -/
theorem projectiveSingleClassNatIsoHomology_generator {P P' : C}
    [Projective P] [Projective P'] (f : P' ⟶ P) (K : CochainComplex C ℤ) (n : ℤ) :
    (singleCohomologyClassPrecomp f n).app K ≫
        (projectiveSingleClassNatIsoHomology P' n).hom.app K =
      (projectiveSingleClassNatIsoHomology P n).hom.app K ≫
        (preadditiveCoyoneda.map f.op).app (K.homology n) := by
  let e := singleCohomologyIso P K n
  let e' := singleCohomologyIso P' K n
  let c := (HomologicalComplex.mapHomologyFunctorIso n
    (preadditiveCoyoneda.obj (op P))).app K
  let c' := (HomologicalComplex.mapHomologyFunctorIso n
    (preadditiveCoyoneda.obj (op P'))).app K
  change (singleCohomologyClassPrecomp f n).app K ≫ e'.inv ≫ c'.hom =
    e.inv ≫ c.hom ≫ (preadditiveCoyoneda.map f.op).app (K.homology n)
  have he : (singleCohomologyClassPrecomp f n).app K ≫ e'.inv =
      e.inv ≫ HomologicalComplex.homologyMap
        (((preadditiveCoyoneda.map f.op).mapHomologicalComplex (.up ℤ)).app K) n := by
    apply (cancel_epi e.hom).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← singleCohomologyIso_generator f K n,
      Category.assoc, Iso.hom_inv_id_assoc]
  have hc := HomologicalComplex.mapHomologyFunctorIso_naturality_transformation
    K n (preadditiveCoyoneda.obj (op P)) (preadditiveCoyoneda.obj (op P'))
      (preadditiveCoyoneda.map f.op)
  change HomologicalComplex.homologyMap
      (((preadditiveCoyoneda.map f.op).mapHomologicalComplex (.up ℤ)).app K) n ≫ c'.hom =
    c.hom ≫ (preadditiveCoyoneda.map f.op).app (K.homology n) at hc
  rw [← Category.assoc, he, Category.assoc, hc]

/-- A quasi-isomorphism induces an isomorphism on every projective single-source
class group, using homology of the original complex. -/
instance projectiveSingleClassMap_isIso (P : C) [Projective P]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) [HomologicalComplex.QuasiIso f] (n : ℤ) :
    IsIso ((singleCohomologyClassFunctor P n).map f) := by
  let e := projectiveSingleClassNatIsoHomology P n
  have he : (singleCohomologyClassFunctor P n).map f =
      e.hom.app K ≫ (preadditiveCoyoneda.obj (op P)).map
        (HomologicalComplex.homologyMap f n) ≫ e.inv.app L := by
    rw [← cancel_mono (e.hom.app L)]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    exact e.hom.naturality f
  rw [he]
  infer_instance

/-- A projective separator detects quasi-isomorphisms through the actual native
single-source class maps in all integer degrees. -/
theorem quasiIso_iff_singleCohomologyClass_maps (P : C) [Projective P]
    (hP : IsSeparator P) {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    HomologicalComplex.QuasiIso f ↔
      ∀ (n : ℤ), IsIso ((singleCohomologyClassFunctor P n).map f) := by
  constructor
  · intro hf
    letI := hf
    intro n
    infer_instance
  · intro hf
    letI : (preadditiveCoyoneda.obj (op P)).Faithful :=
      (isSeparator_iff_faithful_preadditiveCoyoneda P).1 hP
    letI : (preadditiveCoyoneda.obj (op P)).ReflectsIsomorphisms := inferInstance
    rw [HomologicalComplex.quasiIso_iff]
    intro n
    rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
    letI := hf n
    let e := projectiveSingleClassNatIsoHomology P n
    have he : (preadditiveCoyoneda.obj (op P)).map
        (HomologicalComplex.homologyMap f n) =
      e.inv.app K ≫ (singleCohomologyClassFunctor P n).map f ≫ e.hom.app L := by
      rw [← cancel_epi (e.hom.app K)]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
      exact (e.hom.naturality f).symm
    haveI : IsIso ((preadditiveCoyoneda.obj (op P)).map
        (HomologicalComplex.homologyMap f n)) := by rw [he]; infer_instance
    exact isIso_of_reflects_iso (HomologicalComplex.homologyMap f n)
      (preadditiveCoyoneda.obj (op P))

end CategoryTheory.DerivedCoyoneda
