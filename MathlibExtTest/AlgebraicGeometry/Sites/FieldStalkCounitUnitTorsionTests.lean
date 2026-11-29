/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.FieldEquivariantStalkCounitIsomorphism
public import MathlibExt.FieldTheory.Galois.UnitsContinuousModule
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public meta import Mathlib.Tactic.NormNum

/-!
# Torsion unit coefficients in finite-stage field stalk evaluation

The lifted complex unit `I` has order four and nontrivial conjugation action. Its coefficient
carrier lies in universe one, while the real field and complex separable closure lie in zero.
The proved finite-fixing-field theorem supplies a finite Galois stage and an invariant section.
Its actual geometric germ evaluates to `I` under the field-stalk counit.

The germ remains nonzero and has order dividing four. Conjugation changes its evaluated value
to `-I`; squaring coefficients changes it to `-1` and retains a nonzero germ. The same finite
embedding evaluation also detects the conjugate coefficient value. No freeness or flatness of
the torsion coefficient is assumed.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.FieldStalkCounitUnitTorsion

private instance : Algebra.IsQuadraticExtension ℝ ℂ where
  toFree := inferInstance
  finrank_eq_two' := Complex.finrank_real_complex
private instance : IsGalois ℝ ℂ := inferInstance
private instance : IsSepClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩

private abbrev M := GaloisUnits.moduleObj.{0, 0, 1} ℝ ℂ
private def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
private def x : DiscreteAbelianAction.underlying M := GaloisUnits.up.{0, 0, 1} ℝ ℂ unitI
private abbrev conjugation : Gal(ℂ/ℝ) := Complex.conjAe

private lemma x_ne_zero : x ≠ 0 := by
  intro h
  have hi := congrArg (fun z => (GaloisUnits.down ℝ ℂ z).val.im) h
  change (1 : ℝ) = 0 at hi
  norm_num at hi

private lemma x_four_torsion : (4 : ℕ) • x = 0 := by
  apply ULift.ext
  apply Units.ext
  change Complex.I ^ 4 = 1
  exact Complex.I_pow_four

private def L : FiniteGaloisIntermediateField ℝ ℂ :=
  (fieldModule_element_finiteGalois.{0, 1} ℝ ℂ M x).choose
private def m : fieldFiniteGaloisModuleInvariants.{0, 1} ℝ ℂ M L :=
  ⟨x, (fieldModule_element_finiteGalois.{0, 1} ℝ ℂ M x).choose_spec⟩

private abbrev F := fieldInvariantSkyscraperInverseSheaf.{0, 1} ℝ ℂ
private abbrev T := fieldGeometricStalkGaloisFunctor.{0, 1} ℝ ℂ
private abbrev Φ := smallEtaleGeometricPointCommon.{0, 1} (Spec.algebraMap ℝ ℂ)
private abbrev U := fieldFiniteGaloisEtale ℝ ℂ L
private abbrev point := fieldFiniteGaloisPoint ℝ ℂ L
private abbrev ε := fieldEquivariantStalkCounitIso.{0, 1} ℝ ℂ M
private def sectionI : FieldEquivariantFunctions.{0, 1} ℝ ℂ U M :=
  (fieldFiniteGaloisSectionEvaluationAddEquiv.{0, 1} ℝ ℂ M L).symm m
private def germI : DiscreteAbelianAction.underlying (T.obj (F.obj M)) :=
  Φ.toPresheafFiber U (ULift.up point) (F.obj M).obj sectionI

private lemma inverse_stage : DiscreteAbelianAction.homToAdd ε.inv x = germI :=
  fieldEquivariantStalkCounit_inverse_stage.{0, 1} ℝ ℂ M L m

private lemma evaluated_germ : DiscreteAbelianAction.homToAdd ε.hom germI = x := by
  rw [← inverse_stage]
  exact fieldEquivariantStalkCounit_after_inverse.{0, 1} ℝ ℂ M x

example : DiscreteAbelianAction.homToAdd ε.inv x = germI := inverse_stage

example : (GaloisUnits.down ℝ ℂ (DiscreteAbelianAction.homToAdd ε.hom germI)).val =
    Complex.I := by
  rw [evaluated_germ]
  rfl

example : germI ≠ 0 := by
  intro h
  apply x_ne_zero
  rw [← evaluated_germ, h, map_zero]

example : (4 : ℕ) • germI = 0 := by
  rw [← inverse_stage, ← map_nsmul, x_four_torsion, map_zero]

example :
    (GaloisUnits.down ℝ ℂ
      (DiscreteAbelianAction.homToAdd ε.hom (conjugation • germI))).val = -Complex.I := by
  rw [DiscreteAbelianAction.homToAdd_equivariant, evaluated_germ]
  change (starRingEnd ℂ) Complex.I = -Complex.I
  exact Complex.conj_I

example :
    (GaloisUnits.down ℝ ℂ
      ((fieldFiniteGaloisEvaluationAddEquiv.{0, 1} ℝ ℂ M L).symm m
        (conjugation • fieldFiniteGaloisEmbedding ℝ ℂ L))).val = -Complex.I := by
  rw [fieldFiniteGaloisEvaluation_symm_extension.{0, 1} ℝ ℂ M L m
    (conjugation • fieldFiniteGaloisEmbedding ℝ ℂ L) conjugation rfl]
  change (starRingEnd ℂ) Complex.I = -Complex.I
  exact Complex.conj_I

private def squareCoefficient : M ⟶ M :=
  DiscreteAbelianAction.ofAddHom
    ⟨(2 : ℕ) • AddMonoidHom.id _, fun g z => by
      change (2 : ℕ) • (g • z) = g • ((2 : ℕ) • z)
      simpa only [two_nsmul] using (smul_add g z z).symm⟩
private abbrev τ := T.map (F.map squareCoefficient)

private lemma mapped_evaluation :
    DiscreteAbelianAction.homToAdd ε.hom (DiscreteAbelianAction.homToAdd τ germI) =
      DiscreteAbelianAction.homToAdd squareCoefficient x := by
  have h := congrArg (fun f : T.obj (F.obj M) ⟶ M =>
    DiscreteAbelianAction.homToAdd f germI)
    (fieldEquivariantStalkCounit_naturality.{0, 1} ℝ ℂ squareCoefficient)
  have he :
      DiscreteAbelianAction.homToAdd ε.hom (DiscreteAbelianAction.homToAdd τ germI) =
        DiscreteAbelianAction.homToAdd squareCoefficient
          (DiscreteAbelianAction.homToAdd ε.hom germI) := by
    simpa only [DiscreteAbelianAction.homToAdd_comp, AddMonoidHom.comp_apply,
      fieldEquivariantStalkCounitIso_hom] using h
  exact he.trans (congrArg (DiscreteAbelianAction.homToAdd squareCoefficient) evaluated_germ)

private lemma mapped_value :
    (GaloisUnits.down ℝ ℂ
      (DiscreteAbelianAction.homToAdd ε.hom (DiscreteAbelianAction.homToAdd τ germI))).val =
        -1 := by
  rw [mapped_evaluation]
  change Complex.I ^ 2 = -1
  exact Complex.I_sq

example :
    (GaloisUnits.down ℝ ℂ
      (DiscreteAbelianAction.homToAdd ε.hom (DiscreteAbelianAction.homToAdd τ germI))).val =
        -1 := mapped_value

example : DiscreteAbelianAction.homToAdd τ germI ≠ 0 := by
  intro h
  have hv := mapped_value
  rw [h, map_zero] at hv
  have hr := congrArg Complex.re hv
  change (1 : ℝ) = -1 at hr
  norm_num at hr

end MathlibExtTest.FieldStalkCounitUnitTorsion
