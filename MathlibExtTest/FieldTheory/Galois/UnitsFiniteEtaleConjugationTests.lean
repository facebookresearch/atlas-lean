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

end UnitsFiniteEtaleConjugationTests
