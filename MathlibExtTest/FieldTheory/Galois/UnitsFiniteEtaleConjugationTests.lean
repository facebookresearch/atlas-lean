/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.UnitsContinuousModule
import MathlibExt.AlgebraicGeometry.Sites.FieldFiniteEtaleBasis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Ring.Fin
meta import Mathlib.Tactic.NormNum

/-!
# Conjugation on lifted Galois units and finite étale geometric fibers

The quadratic Galois extension ℂ/ℝ has a nontrivial action on the unit i. Its lifted additive
unit coefficient is placed in universe one, while both fields and their Galois group remain
in universe zero. The finite-unit frame maps back to the original unit. The finite étale
fiber comparison also distinguishes the identity and conjugation algebra maps by their
values i and -i.
-/

open CategoryTheory Opposite
noncomputable section
set_option autoImplicit false

namespace UnitsFiniteEtaleConjugationTests

private instance : Algebra.IsQuadraticExtension ℝ ℂ where
  toFree := inferInstance
  finrank_eq_two' := Complex.finrank_real_complex
private instance : IsGalois ℝ ℂ := inferInstance
private instance : Algebra.Etale ℝ ℂ where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  finitePresentation :=
    (Algebra.FinitePresentation.of_finiteType (R := ℝ) (A := ℂ)).mp inferInstance
private abbrev conjugation : Gal(ℂ/ℝ) := Complex.conjAe
private def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
private def x : GaloisUnits.Carrier.{0, 0, 1} ℝ ℂ := GaloisUnits.up ℝ ℂ unitI

private lemma action_value : (GaloisUnits.down ℝ ℂ (conjugation • x)).val = -Complex.I := by
  rw [GaloisUnits.down_action_val]
  exact Complex.conj_I

example : (GaloisUnits.down ℝ ℂ x).val = Complex.I := rfl
example : (GaloisUnits.down ℝ ℂ (conjugation • x)).val = -Complex.I := action_value

example : conjugation • x ≠ x := by
  intro h
  have hv := congrArg (fun y : GaloisUnits.Carrier.{0, 0, 1} ℝ ℂ =>
    (GaloisUnits.down ℝ ℂ y).val) h
  rw [action_value] at hv
  have hx : (GaloisUnits.down ℝ ℂ x).val = Complex.I := rfl
  rw [hx] at hv
  have hi := congrArg Complex.im hv
  norm_num at hi

example : Units.map (GaloisUnits.unitField ℝ ℂ unitI).toIntermediateField.val.toMonoidHom
    (GaloisUnits.unitInField ℝ ℂ unitI) = unitI :=
  GaloisUnits.unitInField_val ℝ ℂ unitI

example : ((GaloisUnits.moduleObj.{0, 0, 1} ℝ ℂ).obj.obj.ρ conjugation).asHom.hom x =
    GaloisUnits.up ℝ ℂ (Units.map conjugation.toRingEquiv.toMonoidHom unitI) :=
  GaloisUnits.module_action_up ℝ ℂ conjugation unitI

example : ((GaloisUnits.moduleObj.{0, 0, 1} ℝ ℂ).obj.obj.ρ conjugation).asHom.hom
    ((2 : ℤ) • x) =
      (2 : ℤ) • ((GaloisUnits.moduleObj.{0, 0, 1} ℝ ℂ).obj.obj.ρ conjugation).asHom.hom x :=
  GaloisUnits.module_action_int ℝ ℂ conjugation 2 x

private abbrev finiteComplex := CommAlgCat.FiniteEtale.of ℝ ℂ
private abbrev fiberComparison :=
  AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleFiberEquiv ℝ ℂ (op finiteComplex)
private abbrev identityPoint := fiberComparison.symm (AlgHom.id ℝ ℂ)
private abbrev conjugatePoint := fiberComparison.symm Complex.conjAe.toAlgHom

example : fiberComparison identityPoint Complex.I = Complex.I := by
  rw [Equiv.apply_symm_apply]
  rfl

example : fiberComparison conjugatePoint Complex.I = -Complex.I := by
  rw [Equiv.apply_symm_apply]
  exact Complex.conj_I

example : identityPoint ≠ conjugatePoint := by
  intro h
  have hm := fiberComparison.symm.injective h
  have hi := congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f Complex.I) hm
  have him := congrArg Complex.im hi
  norm_num at him


/- The spectrum arrow is specified before reading its algebra coordinate. -/
private abbrev directIdentityPoint :
    (AlgebraicGeometry.Scheme.pointSmallEtale
      (AlgebraicGeometry.Spec.algebraMap ℝ ℂ)).fiber.obj
        ((AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleToEtale ℝ).obj
          (op finiteComplex)) :=
  Over.homMk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) (Category.id_comp _)

private abbrev conjugationArrow : op finiteComplex ⟶ op finiteComplex :=
  (ObjectProperty.homMk (CommAlgCat.ofHom Complex.conjAe.toAlgHom)).op

private theorem directIdentityCoordinate :
    fiberComparison directIdentityPoint = AlgHom.id ℝ ℂ := by
  apply AlgHom.ext
  intro z
  change (AlgebraicGeometry.Spec.preimage (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))).hom z = z
  rw [AlgebraicGeometry.Spec.preimage_id]
  rfl

example : fiberComparison directIdentityPoint Complex.I = Complex.I := by
  exact congrArg (fun h : ℂ →ₐ[ℝ] ℂ => h Complex.I) directIdentityCoordinate

private abbrev transportedDirectPoint :=
  (AlgebraicGeometry.Scheme.pointSmallEtale (AlgebraicGeometry.Spec.algebraMap ℝ ℂ)).fiber.map
    ((AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleToEtale ℝ).map
      conjugationArrow) directIdentityPoint

example : fiberComparison transportedDirectPoint Complex.I = -Complex.I := by
  have h := AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleFiberEquiv_naturality
    ℝ ℂ conjugationArrow directIdentityPoint
  rw [directIdentityCoordinate] at h
  exact (congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f Complex.I) h).trans
    (show ((AlgHom.id ℝ ℂ).comp Complex.conjAe.toAlgHom) Complex.I = -Complex.I
      from Complex.conj_I)

/- This is coefficient transport along an actual field map, separately from the Galois action. -/
private def conjugationFieldMap : GaloisUnits.FieldMap ℝ ℂ ℝ ℂ where
  base := RingHom.id ℝ
  extension := Complex.conjAe.toRingEquiv.toRingHom
  comm := by
    ext r
    exact Complex.conjAe.commutes r

private abbrev bundledConjugation :=
  GaloisUnits.FieldMap.coefficientMap.{0, 0, 1, 0, 0} conjugationFieldMap

private lemma bundledConjugation_value :
    (GaloisUnits.down ℝ ℂ (DiscreteAbelianAction.homToAdd bundledConjugation x)).val =
      -Complex.I := by
  have h := GaloisUnits.FieldMap.coefficientMap_up.{0, 0, 1, 0, 0}
    conjugationFieldMap unitI
  have hv := congrArg (fun y : GaloisUnits.Carrier.{0, 0, 1} ℝ ℂ =>
    (GaloisUnits.down ℝ ℂ y).val) h
  exact hv.trans Complex.conj_I

example : (GaloisUnits.down ℝ ℂ
    (DiscreteAbelianAction.homToAdd bundledConjugation x)).val = -Complex.I :=
  bundledConjugation_value

example : DiscreteAbelianAction.homToAdd bundledConjugation ((2 : ℤ) • x) =
    (2 : ℤ) • DiscreteAbelianAction.homToAdd bundledConjugation x :=
  GaloisUnits.FieldMap.coefficientMap_int conjugationFieldMap 2 x

example : (GaloisUnits.down ℝ ℂ
    (DiscreteAbelianAction.homToAdd
      ((GaloisUnits.FieldMap.coefficientCompositionSourceIso.{0, 0, 1, 0, 0, 0, 0}
          conjugationFieldMap conjugationFieldMap).hom ≫
        (DiscreteAbelianAction.res (GaloisUnits.FieldMap.restrictContinuous conjugationFieldMap)).map
          bundledConjugation ≫ bundledConjugation) x)).val = Complex.I := by
  have h := GaloisUnits.FieldMap.coefficientMap_comp.{0, 0, 1, 0, 0, 0, 0}
    conjugationFieldMap conjugationFieldMap
  have hx := congrArg (fun f => DiscreteAbelianAction.homToAdd f x) h
  have hunit := GaloisUnits.FieldMap.coefficientMap_up.{0, 0, 1, 0, 0}
    (GaloisUnits.FieldMap.comp conjugationFieldMap conjugationFieldMap) unitI
  have hv := congrArg (fun y : GaloisUnits.Carrier.{0, 0, 1} ℝ ℂ =>
    (GaloisUnits.down ℝ ℂ y).val) (hx.trans hunit)
  exact hv.trans (show Complex.conjAe (Complex.conjAe Complex.I) = Complex.I
    from Complex.conj_conj Complex.I)


/- Two algebra projections cover the product spectrum jointly, but neither covers alone. -/
private abbrev finiteReal := CommAlgCat.FiniteEtale.of ℝ ℝ
private def realProductCoordinates : (Fin 2 → ℝ) ≃ₐ[ℝ] ℝ × ℝ :=
  { __ := RingEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
    commutes' := fun _ => rfl }
private instance : Algebra.IsFiniteSplit ℝ (ℝ × ℝ) :=
  Algebra.IsFiniteSplit.of_algEquiv realProductCoordinates
private abbrev finiteRealProduct := CommAlgCat.FiniteEtale.of ℝ (ℝ × ℝ)
private abbrev firstProjection : op finiteReal ⟶ op finiteRealProduct :=
  (ObjectProperty.homMk (CommAlgCat.ofHom (AlgHom.fst ℝ ℝ ℝ))).op
private abbrev secondProjection : op finiteReal ⟶ op finiteRealProduct :=
  (ObjectProperty.homMk (CommAlgCat.ofHom (AlgHom.snd ℝ ℝ ℝ))).op
private def projectionFamily : ∀ _i : Bool, op finiteReal ⟶ op finiteRealProduct
  | false => firstProjection
  | true => secondProjection

private lemma firstProjection_points (y : PrimeSpectrum ℝ) :
    ((AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleToEtale ℝ).map
      firstProjection).left y = PrimeSpectrum.comap (RingHom.fst ℝ ℝ) y := rfl
private lemma secondProjection_points (y : PrimeSpectrum ℝ) :
    ((AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleToEtale ℝ).map
      secondProjection).left y = PrimeSpectrum.comap (RingHom.snd ℝ ℝ) y := rfl

example : CategoryTheory.Sieve.ofArrows (fun _ : Bool => op finiteReal) projectionFamily ∈
    AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleTopology ℝ (op finiteRealProduct) := by
  rw [AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleCover_iff]
  ext z
  simp only [Set.mem_univ, iff_true, Set.mem_iUnion, Set.mem_range]
  cases h : (PrimeSpectrum.primeSpectrumProd ℝ ℝ) z with
  | inl y =>
      refine ⟨false, y, ?_⟩
      have hz : (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm (Sum.inl y) = z :=
        (congrArg (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm h).symm.trans
          ((PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm_apply_apply z)
      exact (firstProjection_points y).trans
        ((PrimeSpectrum.primeSpectrumProd_symm_inl y).symm.trans hz)
  | inr y =>
      refine ⟨true, y, ?_⟩
      have hz : (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm (Sum.inr y) = z :=
        (congrArg (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm h).symm.trans
          ((PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm_apply_apply z)
      exact (secondProjection_points y).trans
        ((PrimeSpectrum.primeSpectrumProd_symm_inr y).symm.trans hz)

private abbrev realPrime : PrimeSpectrum ℝ := ⟨⊥, inferInstance⟩

example : CategoryTheory.Sieve.ofArrows (fun _ : Unit => op finiteReal)
    (fun _ => firstProjection) ∉
      AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleTopology ℝ (op finiteRealProduct) := by
  intro h
  have hr := (AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleCover_iff ℝ
    (fun _ : Unit => firstProjection)).mp h
  have hz : (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm (Sum.inr realPrime) ∈
      ⋃ _i : Unit, Set.range
        ((AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleToEtale ℝ).map
          firstProjection).left := by rw [hr]; trivial
  obtain ⟨_, hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨y, hy⟩ := hz
  have he : (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm (Sum.inl y) =
      (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm (Sum.inr realPrime) :=
    (PrimeSpectrum.primeSpectrumProd_symm_inl y).trans ((firstProjection_points y).symm.trans hy)
  have hsum := (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm.injective he
  cases hsum

example : CategoryTheory.Sieve.ofArrows (fun _ : Unit => op finiteReal)
    (fun _ => secondProjection) ∉
      AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleTopology ℝ (op finiteRealProduct) := by
  intro h
  have hr := (AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleCover_iff ℝ
    (fun _ : Unit => secondProjection)).mp h
  have hz : (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm (Sum.inl realPrime) ∈
      ⋃ _i : Unit, Set.range
        ((AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleToEtale ℝ).map
          secondProjection).left := by rw [hr]; trivial
  obtain ⟨_, hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨y, hy⟩ := hz
  have he : (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm (Sum.inr y) =
      (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm (Sum.inl realPrime) :=
    (PrimeSpectrum.primeSpectrumProd_symm_inr y).trans ((secondProjection_points y).symm.trans hy)
  have hsum := (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm.injective he
  cases hsum

example : CategoryTheory.Sieve.ofArrows (fun i : Fin 0 => Fin.elim0 i)
    (fun i : Fin 0 => Fin.elim0 i) ∈
      AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleTopology ℝ
        (AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleEmptyObject ℝ) :=
  AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtale_empty_cover ℝ


/- Distinct coefficient heights retain the independent complex unit and its transport. -/
private abbrev xHeightThree : GaloisUnits.Carrier.{0, 0, 3} ℝ ℂ :=
  GaloisUnits.universeEquiv.{0, 0, 1, 3} ℝ ℂ x

example : (GaloisUnits.down ℝ ℂ xHeightThree).val = Complex.I :=
  congrArg Units.val (GaloisUnits.universeEquiv_down ℝ ℂ x)

example : (GaloisUnits.carrierCoordinates.{0, 0, 3} ℝ ℂ xHeightThree).down.toMul.val =
    Complex.I := by
  rw [GaloisUnits.carrierCoordinates_down]
  exact congrArg Units.val (GaloisUnits.universeEquiv_down ℝ ℂ x)

example : (GaloisUnits.down ℝ ℂ
    (GaloisUnits.universeContinuousEquiv.{0, 0, 1, 3} ℝ ℂ x)).val = Complex.I := rfl

example : GaloisUnits.universeEquiv.{0, 0, 1, 3} ℝ ℂ
      (GaloisUnits.FieldMap.coefficientAddHom.{0, 0, 1, 0, 0} conjugationFieldMap x) =
    GaloisUnits.FieldMap.coefficientAddHom.{0, 0, 3, 0, 0} conjugationFieldMap xHeightThree :=
  GaloisUnits.FieldMap.coefficientAddHom_universe conjugationFieldMap x

example : (GaloisUnits.down ℝ ℂ
    (GaloisUnits.FieldMap.coefficientAddHom.{0, 0, 3, 0, 0}
      conjugationFieldMap xHeightThree)).val = -Complex.I := by
  change (starRingEnd ℂ) Complex.I = -Complex.I
  exact Complex.conj_I

/- Apply the actual restricted automorphism, independently of the coefficient-map control. -/
example : GaloisUnits.FieldMap.restrictHom conjugationFieldMap conjugation Complex.I =
    -Complex.I := by
  have h := GaloisUnits.FieldMap.restrictHom_comm conjugationFieldMap conjugation Complex.I
  apply Complex.conjAe.injective
  change (starRingEnd ℂ) (GaloisUnits.FieldMap.restrictHom conjugationFieldMap conjugation Complex.I) =
    (starRingEnd ℂ) (-Complex.I)
  have hI : conjugationFieldMap.extension Complex.I = -Complex.I := Complex.conj_I
  exact h.trans (congrArg (fun z : ℂ => conjugation z) hI)


/- The same two specified arrows form a finite covering presieve in the public coverage. -/
example : Presieve.ofArrows (fun _ : ULift.{1} Bool => op finiteReal)
      (fun i => projectionFamily i.down) ∈
    (AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleFiniteCoverage ℝ).coverings
      (op finiteRealProduct) := by
  refine ⟨ULift.{1} Bool, (fun _ => op finiteReal),
    (fun i => projectionFamily i.down), inferInstance, rfl, ?_⟩
  rw [AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteEtaleCover_iff]
  ext z
  simp only [Set.mem_univ, iff_true, Set.mem_iUnion, Set.mem_range]
  cases h : (PrimeSpectrum.primeSpectrumProd ℝ ℝ) z with
  | inl y =>
      refine ⟨ULift.up false, y, ?_⟩
      have hz : (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm (Sum.inl y) = z :=
        (congrArg (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm h).symm.trans
          ((PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm_apply_apply z)
      exact (firstProjection_points y).trans
        ((PrimeSpectrum.primeSpectrumProd_symm_inl y).symm.trans hz)
  | inr y =>
      refine ⟨ULift.up true, y, ?_⟩
      have hz : (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm (Sum.inr y) = z :=
        (congrArg (PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm h).symm.trans
          ((PrimeSpectrum.primeSpectrumProd ℝ ℝ).symm_apply_apply z)
      exact (secondProjection_points y).trans
        ((PrimeSpectrum.primeSpectrumProd_symm_inr y).symm.trans hz)


/- The ordinary lifted real unit type keeps its inherited topology; only the new wrapper is discrete. -/
example : (inferInstance : TopologicalSpace (ULift.{1} (Additive ℝˣ))) =
    TopologicalSpace.induced ULift.down (inferInstance : TopologicalSpace (Additive ℝˣ)) := rfl

example : DiscreteTopology (GaloisUnits.Carrier.{0, 0, 1} ℝ ℂ) := inferInstance

end UnitsFiniteEtaleConjugationTests
