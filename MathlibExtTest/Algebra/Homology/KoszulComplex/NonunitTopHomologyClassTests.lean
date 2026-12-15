/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.TopTensorHomologyReaders
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Original mod-four top homology class under a nonunit matrix and residue coefficients

The functional is `(2,0)` on the original free two-generator module. Coefficient two times
the ordered top wedge is a cycle, proved before its native homology class is defined. There
are no incoming degree-two boundaries, and its actual homology reader is the nonzero value
two. The compatible matrix `diag(1,2)` and the noninjective residue coefficient map both
kill this actual class. Scalars two and three respectively annihilate and fix it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory KoszulComplex
open scoped TensorProduct

namespace MathlibExtTest.KoszulComplex.NonunitTopHomologyClass

private abbrev R := ZMod 4
private abbrev V := Fin 2 →₀ R
private def basis : Module.Basis (Fin 2) R V := Finsupp.basisSingleOne
private def functional : V →ₗ[R] R :=
  Finsupp.linearCombination R (fun i : Fin 2 => Fin.cases 2 (fun _ => 0) i)
private def secondDouble : Module.End R V :=
  Finsupp.linearCombination R (fun i : Fin 2 =>
    Fin.cases (Finsupp.single 0 1) (fun _ => Finsupp.single 1 2) i)
private abbrev C := ModuleCat.of R R
private abbrev K := ((ModuleCat.uliftFunctor.{0, 0} R).mapHomologicalComplex
  (ComplexShape.down ℕ)).obj (complex R V functional)
private abbrev TK := (((ModuleCat.tensorBifunctorAt.{0, 0, 0} R).obj C).mapHomologicalComplex
  (ComplexShape.down ℕ)).obj K

private theorem secondDouble_single (r : R) (i : Fin 2) :
    secondDouble (Finsupp.single i r) =
      r • Fin.cases (Finsupp.single 0 1) (fun _ => Finsupp.single 1 2) i := by
  rw [secondDouble, Finsupp.linearCombination_single]

private theorem secondDouble_functional : functional.comp secondDouble = functional := by
  apply Finsupp.lhom_ext
  intro i r
  fin_cases i <;>
    simp [LinearMap.comp_apply, secondDouble_single, functional, map_smul,
      Finsupp.linearCombination_single, smul_eq_mul, mul_assoc] <;> norm_num

private theorem secondDouble_matrix :
    LinearMap.toMatrix basis basis secondDouble = !![1, 0; 0, 2] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, basis, Finsupp.coe_basisSingleOne, secondDouble_single,
      Finsupp.single_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem secondDouble_det : (LinearMap.toMatrix basis basis secondDouble).det = 2 := by
  rw [secondDouble_matrix, Matrix.det_fin_two_of]
  norm_num

private theorem original_cycle :
    (TK.sc 2).g.hom ((2 : R) ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R 2 basis)) = 0 := by
  apply tensorTopVector_cycle.{0, 0, 0, 0, 0} R C 1 basis functional 2
  intro i
  fin_cases i <;>
    simp [functional, basis, Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single,
      smul_eq_mul] <;> norm_num

private def originalClass : TK.homology 2 :=
  tensorTopClass.{0, 0, 0, 0, 0} R C 2 basis functional 2 original_cycle
private abbrev reader := tensorTopHomologyReader.{0, 0, 0, 0, 0} R C 2 basis functional
private def generatorAction := liftedGeneratorTensorHomologyMap.{0, 0, 0, 0, 0}
  R C functional functional secondDouble secondDouble_functional 2

/-- The original coefficient vector is an actual cycle before any homology reader is used. -/
theorem original_top_vector_is_cycle :
    (TK.sc 2).g.hom ((2 : R) ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R 2 basis)) = 0 := original_cycle

/-- The original native top homology class has actual coefficient two. -/
theorem original_class_read : reader originalClass = 2 :=
  tensorTopHomologyReader_class R C 2 basis functional 2 original_cycle

/-- The original class is nonzero because its genuine homology reader is nonzero. -/
theorem original_class_ne_zero : originalClass ≠ 0 := by
  intro h
  have h2 := congrArg reader h
  rw [original_class_read, map_zero] at h2
  exact (by decide : (2 : R) ≠ 0) h2

/-- The actual nonunit generator matrix preserves the original functional. -/
theorem actual_generator_functional : functional.comp secondDouble = functional :=
  secondDouble_functional

/-- The compatible generator map has determinant two, computed from its actual matrix. -/
theorem actual_generator_determinant :
    (LinearMap.toMatrix basis basis secondDouble).det = 2 := secondDouble_det

/-- The actual generator homology map kills the defined nonzero class. -/
theorem generator_kills_original_class : generatorAction.hom originalClass = 0 := by
  apply tensorTopHomologyReader_injective R C 2 basis functional
  rw [map_zero]
  have h := tensorTopClass_generator_reader R C 2 basis basis functional functional
    secondDouble secondDouble_functional 2 original_cycle
  rw [secondDouble_det] at h
  calc
    reader (generatorAction.hom originalClass) = (2 : R) • (2 : R) := h
    _ = 0 := by norm_num [smul_eq_mul]

/-- The generator-induced top homology map is not monic on actual homology. -/
theorem generator_homology_not_mono : ¬ Mono generatorAction := by
  intro h
  have hi := (ModuleCat.mono_iff_injective generatorAction).mp h
  exact original_class_ne_zero (hi (by rw [generator_kills_original_class, map_zero]))

private def residue : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
local instance : Algebra R (ZMod 2) := residue.toAlgebra
private abbrev D := ModuleCat.of R (ZMod 2)
private def coefficient : C ⟶ D := ModuleCat.ofHom (Algebra.linearMap R (ZMod 2))
private def coefficientAction := HomologicalComplex.homologyMap
  (liftedGeneratorTensorCoefficientMap.{0, 0, 0, 0, 0} R coefficient functional) 2
private abbrev targetReader :=
  tensorTopHomologyReader.{0, 0, 0, 0, 0} R D 2 basis functional
private theorem coefficient_two : coefficient.hom (2 : R) = 0 := by
  change residue (2 : R) = 0
  decide

/-- The coefficient map itself is noninjective on the original scalar two. -/
theorem coefficient_not_injective : ¬ Function.Injective coefficient.hom := by
  intro hi
  exact (by decide : (2 : R) ≠ 0) (hi (by rw [coefficient_two, map_zero]))

/-- The noninjective coefficient map kills the same actual native top class. -/
theorem coefficient_kills_original_class : coefficientAction.hom originalClass = 0 := by
  apply tensorTopHomologyReader_injective R D 2 basis functional
  rw [map_zero]
  have h := tensorTopClass_coefficient_reader R coefficient 2 basis functional 2 original_cycle
  change targetReader (coefficientAction.hom originalClass) = coefficient.hom (2 : R) at h
  rw [coefficient_two] at h
  exact h

/-- The actual coefficient homology map is not monic on the original class. -/
theorem coefficient_homology_not_mono : ¬ Mono coefficientAction := by
  intro h
  have hi := (ModuleCat.mono_iff_injective coefficientAction).mp h
  exact original_class_ne_zero (hi (by rw [coefficient_kills_original_class, map_zero]))

/-- Native scalar two annihilates the original nonzero top homology class. -/
theorem twice_original_class : (2 : R) • originalClass = 0 := by
  apply tensorTopHomologyReader_injective R C 2 basis functional
  simpa only [map_smul, original_class_read, map_zero] using
    (show (2 : R) • (2 : R) = 0 by norm_num [smul_eq_mul])

/-- Native scalar three fixes the original nonzero top homology class. -/
theorem three_fixes_original_class : (3 : R) • originalClass = originalClass := by
  apply tensorTopHomologyReader_injective R C 2 basis functional
  simpa only [map_smul, original_class_read] using
    (show (3 : R) • (2 : R) = 2 by norm_num [smul_eq_mul])

end MathlibExtTest.KoszulComplex.NonunitTopHomologyClass
