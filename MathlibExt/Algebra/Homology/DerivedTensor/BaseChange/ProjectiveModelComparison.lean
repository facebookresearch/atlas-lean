/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.DerivedProjection
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Nonflat scalar extension of actual projective-model comparisons

Scalar extension is additive and therefore preserves actual homotopies and actual homotopy
equivalences. A QI between bounded-above projective complexes is a native homotopy equivalence,
so it remains a QI after arbitrary scalar extension, without scalar flatness.

Actual original projective augmentations give canonical comparison homotopies. Extending
those homotopies compares the full-derived base-changed tensor functors. This argument never
requires the ordinary extended augmentations themselves to be QIs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u

namespace ModuleCat.DerivedTensor.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Native additive scalar extension transports an actual projective-model homotopy equivalence. -/
def extendedHomotopyEquiv (f : R →+* S) {P P' : Complex R} (e : HomotopyEquiv P P') :
    HomotopyEquiv ((extension f).obj P) ((extension f).obj P') := by
  letI := extendModules_additive.{u, u, 0} f
  exact (extendModules.{u, u, 0} f).mapHomotopyEquiv e

/-- An actual QI between bounded-above projective complexes is preserved by nonflat scalar
extension. Native K-projective comparison gives the actual homotopy equivalence first. -/
theorem extension_projective_map_quasiIso (f : R →+* S)
    (P P' : Complex R) (d d' : ℤ) [P.IsStrictlyLE d] [P'.IsStrictlyLE d']
    [∀ i : ℤ, Projective (P.X i)] [∀ i : ℤ, Projective (P'.X i)]
    (p : P ⟶ P') [QuasiIso p] : QuasiIso ((extension f).map p) := by
  letI : P.IsKProjective := CochainComplex.isKProjective_of_projective P d
  letI : P'.IsKProjective := CochainComplex.isKProjective_of_projective P' d'
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKProjective.quasiIso_iff p).mp inferInstance
  exact (extendedHomotopyEquiv f e).quasiIso_hom

variable [HasDerivedCategory (ModuleCat.{u} R)] [HasDerivedCategory (ModuleCat.{u} S)]

/-- Original actual projective-model augmentations give a canonical full-derived comparison
after arbitrary scalar extension. The original QIs earn comparison homotopies; their scalar
extensions are not assumed to be QIs to the ordinary extended target. -/
def baseChangedProjectiveModelComparison (f : R →+* S)
    {P P' A : Complex R} (d d' : ℤ) [P.IsStrictlyLE d] [P'.IsStrictlyLE d']
    [∀ i : ℤ, Projective (P.X i)] [∀ i : ℤ, Projective (P'.X i)]
    (q : P ⟶ A) [QuasiIso q] (r : P' ⟶ A) [QuasiIso r] :
    baseChangedTensor f P d ≅ baseChangedTensor f P' d' := by
  letI : P.IsKProjective := CochainComplex.isKProjective_of_projective P d
  letI : P'.IsKProjective := CochainComplex.isKProjective_of_projective P' d'
  letI := extended_uniform_isKFlat f P d
  letI := extended_uniform_isKFlat f P' d'
  exact localizedTensorHomotopyEquivIso
    (extendedHomotopyEquiv f (projectiveAugmentationHomotopyEquiv q r))

/-- Every derived target coefficient morphism respects the actual nonflat model comparison. -/
theorem baseChangedProjectiveModelComparison_naturality (f : R →+* S)
    {P P' A : Complex R} (d d' : ℤ) [P.IsStrictlyLE d] [P'.IsStrictlyLE d']
    [∀ i : ℤ, Projective (P.X i)] [∀ i : ℤ, Projective (P'.X i)]
    (q : P ⟶ A) [QuasiIso q] (r : P' ⟶ A) [QuasiIso r]
    {X Y : DerivedCategory (ModuleCat.{u} S)} (g : X ⟶ Y) :
    (baseChangedTensor f P d).map g ≫
        (baseChangedProjectiveModelComparison f d d' q r).hom.app Y =
      (baseChangedProjectiveModelComparison f d d' q r).hom.app X ≫
        (baseChangedTensor f P' d').map g :=
  (baseChangedProjectiveModelComparison f d d' q r).hom.naturality g

/-- Original comparison composition is retained after nonflat extension and tensor
localization, by transporting the actual canonical comparison homotopy. -/
theorem baseChangedProjectiveModelComparison_trans (f : R →+* S)
    {P P' P'' A : Complex R} (d d' d'' : ℤ)
    [P.IsStrictlyLE d] [P'.IsStrictlyLE d'] [P''.IsStrictlyLE d'']
    [∀ i : ℤ, Projective (P.X i)] [∀ i : ℤ, Projective (P'.X i)]
    [∀ i : ℤ, Projective (P''.X i)]
    (q : P ⟶ A) [QuasiIso q] (r : P' ⟶ A) [QuasiIso r]
    (s : P'' ⟶ A) [QuasiIso s] :
    (baseChangedProjectiveModelComparison f d d' q r).hom ≫
        (baseChangedProjectiveModelComparison f d' d'' r s).hom =
      (baseChangedProjectiveModelComparison f d d'' q s).hom := by
  letI : P.IsKProjective := CochainComplex.isKProjective_of_projective P d
  letI : P'.IsKProjective := CochainComplex.isKProjective_of_projective P' d'
  letI : P''.IsKProjective := CochainComplex.isKProjective_of_projective P'' d''
  letI := extended_uniform_isKFlat f P d
  letI := extended_uniform_isKFlat f P' d'
  letI := extended_uniform_isKFlat f P'' d''
  letI := extendModules_additive.{u, u, 0} f
  have h := HomotopyCategory.homotopyOfEq
    ((projectiveAugmentationHomotopyEquiv q r).hom ≫
      (projectiveAugmentationHomotopyEquiv r s).hom)
    (projectiveAugmentationHomotopyEquiv q s).hom (by
      rw [Functor.map_comp, projectiveAugmentationHomotopyEquiv_hom_map,
        projectiveAugmentationHomotopyEquiv_hom_map,
        projectiveAugmentationHomotopyEquiv_hom_map,
        projectiveAugmentationHomotopyComparison_trans])
  have he := (extendModules.{u, u, 0} f).mapHomotopy h
  change localizedTensorMap _ ≫ localizedTensorMap _ = localizedTensorMap _
  rw [← localizedTensorMap_comp]
  exact localizedTensorMap_eq_of_homotopy (by
    simpa only [Functor.map_comp] using he)

end ModuleCat.DerivedTensor.BaseChange
