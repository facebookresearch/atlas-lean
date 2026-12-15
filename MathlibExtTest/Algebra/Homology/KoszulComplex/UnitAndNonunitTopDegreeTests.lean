/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.GeneratorTopDegreeReaders
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Native top-degree and homology comparisons for mod-four unit and nonunit generators

The coefficient ring is ZMod4 and the generator module is its original two-element free
module. The diagonal(3,1) has its actual inverse and preserves the functional(2,0). Its native
Koszul/tensor homology comparison is earned from this actual equivalence. The same top reader
reads3 for diagonal(3,1) and2 for diagonal(2,1), retaining the original basis wedge.

The tensor top reader acts on the original coefficient element, including the value2 where
the nonunit determinant gives zero and the unit determinant gives the same nonzero value.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory KoszulComplex
open scoped TensorProduct

namespace MathlibExtTest.KoszulComplex.UnitAndNonunitTopDegree

private abbrev R := ZMod 4
private abbrev V := Fin 2 →₀ R

private def diagonal (r : R) : Module.End R V :=
  Finsupp.linearCombination R (fun i : Fin 2 =>
    Fin.cases (Finsupp.single 0 r) (fun _ => Finsupp.single 1 1) i)

private def basis : Module.Basis (Fin 2) R V := Finsupp.basisSingleOne

private def functional : V →ₗ[R] R :=
  Finsupp.linearCombination R (fun i : Fin 2 => Fin.cases 2 (fun _ => 0) i)

private def originalTop : ⋀[R]^2 V := exteriorPower.ιMulti R 2 basis

private theorem diagonal_single (r s : R) (i : Fin 2) :
    diagonal r (Finsupp.single i s) =
      s • Fin.cases (Finsupp.single 0 r) (fun _ => Finsupp.single 1 1) i := by
  rw [diagonal, Finsupp.linearCombination_single]

private theorem diagonal_three_square : (diagonal 3).comp (diagonal 3) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i s
  fin_cases i <;>
    simp [diagonal_single, map_smul, Finsupp.smul_single, smul_eq_mul, mul_assoc]
  <;> norm_num

private def actualEquiv : V ≃ₗ[R] V :=
  { (diagonal 3) with
    invFun := diagonal 3
    left_inv := fun v => LinearMap.congr_fun diagonal_three_square v
    right_inv := fun v => LinearMap.congr_fun diagonal_three_square v }

private theorem actualEquiv_functional : functional.comp actualEquiv.toLinearMap = functional := by
  apply Finsupp.lhom_ext
  intro i s
  fin_cases i <;>
    simp [actualEquiv, diagonal_single, functional, Finsupp.linearCombination_single,
      smul_eq_mul, mul_assoc] <;> norm_num

private theorem diagonal_matrix (r : R) :
    LinearMap.toMatrix basis basis (diagonal r) = !![r, 0; 0, 1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, basis, Finsupp.coe_basisSingleOne,
      diagonal_single, Finsupp.single_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem diagonal_det (r : R) : (LinearMap.toMatrix basis basis (diagonal r)).det = r := by
  rw [diagonal_matrix, Matrix.det_fin_two_of]
  simp only [mul_one, mul_zero, sub_zero]

/-- The actual diagonal-three linear equivalence has the original diagonal matrix map. -/
theorem actual_unit_generator_map : actualEquiv.toLinearMap = diagonal 3 := rfl

/-- The actual unit generator map preserves the given original functional(2,0). -/
theorem actual_unit_functional : functional.comp actualEquiv.toLinearMap = functional :=
  actualEquiv_functional

/-- The native actual generator equivalence supplies the whole original Koszul comparison. -/
theorem actual_unit_Koszul_component :
    ((liftedGeneratorIso.{0, 0, 0, 0} R functional functional actualEquiv
      actualEquiv_functional).hom.f 2).hom (ULift.up originalTop) =
      ULift.up (exteriorPower.map 2 (diagonal 3) originalTop) := rfl

/-- The original native unit top-degree reader has value three. -/
theorem unit_original_top_read :
    generatorTopReader R 2 basis (exteriorPower.map 2 (diagonal 3) originalTop) = 3 := by
  rw [originalTop, generatorTopReader_map, diagonal_det]

/-- The same original native nonunit top-degree reader has value two. -/
theorem nonunit_original_top_read :
    generatorTopReader R 2 basis (exteriorPower.map 2 (diagonal 2) originalTop) = 2 := by
  rw [originalTop, generatorTopReader_map, diagonal_det]

/-- The original nonunit image is nonzero, independently detected by its actual top reader. -/
theorem nonunit_original_top_nonzero : exteriorPower.map 2 (diagonal 2) originalTop ≠ 0 := by
  intro h
  have hr := nonunit_original_top_read
  rw [h, map_zero] at hr
  exact (by decide : (0 : R) ≠ 2) hr

/-- The nonunit top determinant is not a unit in the actual coefficient ring. -/
theorem actual_nonunit_determinant :
    ¬ IsUnit (LinearMap.toMatrix basis basis (diagonal 2)).det := by
  rw [diagonal_det]
  decide

/-- The actual unit determinant is a unit; its equivalence was constructed before this reader. -/
theorem actual_unit_determinant : IsUnit (LinearMap.toMatrix basis basis (diagonal 3)).det := by
  rw [diagonal_det]
  decide

/-- The unit tensor top reader retains the original nonzero coefficient two. -/
theorem unit_tensor_original_two_read :
    generatorTensorTopReader R (ModuleCat.of R R) 2 basis
        (TensorProduct.map LinearMap.id (exteriorPower.map 2 (diagonal 3))
          ((2 : R) ⊗ₜ[R] originalTop)) = 2 := by
  rw [originalTop, generatorTensorTopReader_map, diagonal_det]
  norm_num [smul_eq_mul]

/-- The same original coefficient is annihilated in the nonunit tensor top readout. -/
theorem nonunit_tensor_original_two_read :
    generatorTensorTopReader R (ModuleCat.of R R) 2 basis
        (TensorProduct.map LinearMap.id (exteriorPower.map 2 (diagonal 2))
          ((2 : R) ⊗ₜ[R] originalTop)) = 0 := by
  rw [originalTop, generatorTensorTopReader_map, diagonal_det]
  norm_num [smul_eq_mul]

/-- Every actual generator-equivalence tensor model has its native all-degree homology Iso. -/
theorem actual_unit_tensor_homology_map (n : ℕ) :
    (liftedGeneratorTensorHomologyIso.{0, 0, 0, 0, 0} R (ModuleCat.of R R)
      functional functional actualEquiv actualEquiv_functional n).hom =
      liftedGeneratorTensorHomologyMap R (ModuleCat.of R R) functional functional
        actualEquiv.toLinearMap actualEquiv_functional n := rfl

/-- The same exact equivalence compares tensor homology for the residue coefficient module. -/
theorem actual_unit_residue_tensor_homology_map (n : ℕ) :
    (liftedGeneratorTensorHomologyIso.{0, 0, 0, 0, 0} R
      ((ModuleCat.restrictScalars (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))).obj
        (ModuleCat.of (ZMod 2) (ZMod 2)))
      functional functional actualEquiv actualEquiv_functional n).hom =
      liftedGeneratorTensorHomologyMap R
        ((ModuleCat.restrictScalars (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))) functional functional
            actualEquiv.toLinearMap actualEquiv_functional n := rfl

end MathlibExtTest.KoszulComplex.UnitAndNonunitTopDegree
