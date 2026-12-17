/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.UnitIdealContraction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# An integral unit ideal and its actual torsion-coefficient contraction

Neither integer generator two nor three is a unit, but the original vector `(-1,1)`
evaluates to one. The native scalar null-homotopy therefore contracts the same Koszul
model before and after tensoring with `ℤ/6`. Its contracting maps commute with the
original coefficient map, and every actual homology class vanishes in every degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory KoszulComplex

namespace MathlibExtTest.KoszulComplex.IntegralUnitIdealContraction

private abbrev R := ℤ
private abbrev V := Fin 2 →₀ R
private def functional : V →ₗ[R] R :=
  Finsupp.linearCombination R (fun i : Fin 2 => Fin.cases 2 (fun _ => 3) i)
private def unitVector : V := Finsupp.single 0 (-1) + Finsupp.single 1 1
private theorem unitVector_eval : functional unitVector = 1 := by
  norm_num [functional, unitVector, map_add, Finsupp.linearCombination_single, smul_eq_mul]
private abbrev C := ModuleCat.of R R
private abbrev D := ModuleCat.of R (ZMod 6)
private def coefficient : C ⟶ D :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R (ZMod 6) 1)
private abbrev K := ((ModuleCat.uliftFunctor.{0, 0} R).mapHomologicalComplex
  (ComplexShape.down ℕ)).obj (complex R V functional)
private abbrev TC := (((ModuleCat.tensorBifunctorAt.{0, 0, 0} R).obj C).mapHomologicalComplex
  (ComplexShape.down ℕ)).obj K
private abbrev TD := (((ModuleCat.tensorBifunctorAt.{0, 0, 0} R).obj D).mapHomologicalComplex
  (ComplexShape.down ℕ)).obj K
private def HC : Homotopy (𝟙 TC) 0 :=
  unitGeneratorTensorContraction.{0, 0, 0, 0, 0} R C functional unitVector unitVector_eval
private def HD : Homotopy (𝟙 TD) 0 :=
  unitGeneratorTensorContraction.{0, 0, 0, 0, 0} R D functional unitVector unitVector_eval

/-- The original integer vector evaluates to one before any contracting data are chosen. -/
theorem actual_unit_vector : functional unitVector = 1 := unitVector_eval

/-- Neither original generator is an integer unit. -/
theorem individual_generators_not_units : ¬ IsUnit (2 : ℤ) ∧ ¬ IsUnit (3 : ℤ) := by norm_num

/-- The actual coefficient range ideal is the unit ideal. -/
theorem original_ideal_top : ideal R V functional = ⊤ :=
  (ideal_eq_top_iff_exists_unitVector R functional).mpr ⟨unitVector, unitVector_eval⟩

/-- The original untensored native Koszul model is contractible. -/
theorem original_native_contraction : Nonempty (Homotopy (𝟙 (complex R V functional)) 0) :=
  (nonempty_contraction_iff_ideal_eq_top R functional).mpr original_ideal_top

/-- The same actual lifted integer coefficient model has its native contracting homotopy. -/
theorem original_tensor_contraction : Nonempty (Homotopy (𝟙 TC) 0) := ⟨HC⟩

/-- Torsion coefficients have the same native contracting homotopy without a flatness input. -/
theorem torsion_tensor_contraction : Nonempty (Homotopy (𝟙 TD) 0) := ⟨HD⟩

/-- The actual coefficient map sends the original integer unit to the torsion unit. -/
theorem coefficient_unit_read : coefficient.hom (1 : ℤ) = 1 := by
  change (1 : ℤ) • (1 : ZMod 6) = 1
  simp

/-- The same original coefficient map is noninjective. -/
theorem coefficient_not_injective : ¬ Function.Injective coefficient.hom := by
  intro hi
  have h6 : coefficient.hom (6 : ℤ) = coefficient.hom 0 := by
    have hz : coefficient.hom (6 : ℤ) = 0 := by
      change (6 : ℤ) • (1 : ZMod 6) = 0
      norm_num
    simpa only [map_zero] using hz
  exact (by norm_num : (6 : ℤ) ≠ 0) (hi h6)

/-- Every original integer-coefficient native homology class vanishes in every degree. -/
theorem original_all_degree_zero (j : ℕ) (z : TC.homology j) : z = 0 :=
  unitGeneratorTensor_homology_eq_zero R C functional unitVector unitVector_eval j z

/-- Every actual torsion-coefficient native homology class vanishes in every degree. -/
theorem torsion_all_degree_zero (j : ℕ) (z : TD.homology j) : z = 0 :=
  unitGeneratorTensor_homology_eq_zero R D functional unitVector unitVector_eval j z

/-- The actual coefficient chain map commutes with the same native contracting components. -/
theorem actual_coefficient_contraction_square (i j : ℕ) :
    HC.hom i j ≫ (liftedGeneratorTensorCoefficientMap R coefficient functional).f j =
      (liftedGeneratorTensorCoefficientMap R coefficient functional).f i ≫ HD.hom i j :=
  unitGeneratorTensorContraction_coefficient R coefficient functional unitVector unitVector_eval i j

end MathlibExtTest.KoszulComplex.IntegralUnitIdealContraction
