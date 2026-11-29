/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Matrix.HermitianPseudoInverseUnique
public import MathlibExt.Analysis.Matrix.PosSemidefUnitVector
public import MathlibExt.Analysis.Matrix.ZeroExtension
public import MathlibExt.Analysis.InnerProductSpace.SingularValuesScalar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
The singular Hermitian matrix [1,I;-I,1] has pseudoinverse one quarter of itself and
support one half of itself. A second nonreal Hermitian matrix has a concrete negative
unit-vector witness. Scalar singular-value laws are applied to a nonreal rectangular
map between distinct Euclidean spaces. Zero padding uses exactly the row-sum seminorm
specified by its API, and the empty matrix retains the total zero convention.
The non-Hermitian matrix [0,1;0,0] tests the zero fallback of both spectral constructions.
The same negative witness is tested on the actual Euclidean unit sphere, with coordinate
preservation in both directions and the empty-index boundary.
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder

namespace NonrealFiniteGeometry

private def A : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then 1 else if i = 0 then Complex.I else -Complex.I

private def P : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℂ) • A
private def S : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • A

private theorem hermitian_A : A.IsHermitian := by
  change Aᴴ = A
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.conjTranspose_apply]

private theorem apa : A * P * A = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [A, P, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

private theorem pap : P * A * P = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [A, P, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

private theorem ap_hermitian : (A * P).IsHermitian := by
  change (A * P)ᴴ = A * P
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [A, P, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

private theorem pa_hermitian : (P * A).IsHermitian := by
  change (P * A)ᴴ = P * A
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [A, P, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

private theorem inverse_A : Matrix.spectralPseudoInverse A = P :=
  (Matrix.eq_spectralPseudoInverse_of_penrose
    hermitian_A apa pap ap_hermitian pa_hermitian).symm

private theorem support_A : Matrix.spectralSupport A = S := by
  rw [← hermitian_A.mul_spectralPseudoInverse_eq_spectralSupport, inverse_A]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [A, P, S, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

example : A.IsHermitian ∧ A.det = 0 ∧ A 0 1 = Complex.I := by
  refine ⟨hermitian_A, ?_, ?_⟩
  · norm_num [A, Matrix.det_fin_two]
  · norm_num [A]

example : (Matrix.spectralPseudoInverse A) 0 1 = Complex.I / 4 ∧
    (Matrix.spectralSupport A) 0 1 = Complex.I / 2 := by
  rw [inverse_A, support_A]
  constructor <;> apply Complex.ext <;>
    norm_num [A, P, S, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply]

private def B : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then 0 else if i = 0 then Complex.I else -Complex.I

private theorem hermitian_B : B.IsHermitian := by
  change Bᴴ = B
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.conjTranspose_apply]

private def negativeUnit : Complex.UnitVector (Fin 2) where
  coord i := if i = 0 then (3 * Complex.I / 5) else -4 / 5
  normalized' := by
    apply Complex.ext <;>
      norm_num [Fin.sum_univ_two, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem negative_value :
    star negativeUnit.coord ⬝ᵥ (B *ᵥ negativeUnit.coord) = (-24 / 25 : ℂ) := by
  apply Complex.ext <;>
    norm_num [negativeUnit, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

example : ¬ B.PosSemidef := by
  apply (Matrix.not_posSemidef_iff_exists_unitVector_neg hermitian_B).2
  refine ⟨negativeUnit, ?_⟩
  rw [negative_value, Complex.neg_iff]
  norm_num

private def rectangular : Matrix (Fin 3) (Fin 2) ℂ :=
  fun i j => if i = 0 ∧ j = 0 then 2 * Complex.I
    else if i = 1 ∧ j = 1 then 1 else 0

example : (Complex.I • rectangular.toEuclideanLin).singularValues 0 =
    rectangular.toEuclideanLin.singularValues 0 := by
  rw [LinearMap.singularValues_smul]
  norm_num

example : ((2 * Complex.I) • rectangular.toEuclideanLin).singularValues 1 =
    2 * rectangular.toEuclideanLin.singularValues 1 := by
  rw [LinearMap.singularValues_smul]
  norm_num [norm_mul]

example : Matrix.spectralPseudoInverse (0 : Matrix (Fin 0) (Fin 0) ℂ) = 0 ∧
    Matrix.spectralSupport (0 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := by
  simp

section RowSeminorm

example :
    @norm (Matrix (Fin 3) (Fin 3) ℂ)
        (Matrix.linftyOpSeminormedAddCommGroup :
          SeminormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℂ)).toNorm
        (Matrix.zeroExtend (show 2 ≤ 3 by norm_num) A) =
      @norm (Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.linftyOpSeminormedAddCommGroup :
          SeminormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ)).toNorm A :=
  Matrix.linfty_opNorm_zeroExtend (show 2 ≤ 3 by norm_num) A

end RowSeminorm


private def N : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

private theorem nonzero_N : N ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [N] at h01

private theorem not_hermitian_N : ¬ N.IsHermitian := by
  intro h
  change Nᴴ = N at h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [N, Matrix.conjTranspose_apply] at h01

example : N ≠ 0 ∧ ¬ N.IsHermitian ∧
    Matrix.spectralPseudoInverse N = 0 ∧ Matrix.spectralSupport N = 0 := by
  refine ⟨nonzero_N, not_hermitian_N, ?_, ?_⟩
  · change cfc (fun x : ℝ => x⁻¹) N = 0
    exact cfc_apply_of_not_predicate (R := ℝ) N not_hermitian_N
  · change cfc (fun x : ℝ => if x = 0 then 0 else 1) N = 0
    exact cfc_apply_of_not_predicate (R := ℝ) N not_hermitian_N


private def negativeSphere : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  Complex.UnitVector.equivUnitEuclideanSphere (Fin 2) negativeUnit

private theorem negativeSphere_coord (i : Fin 2) :
    negativeSphere.val i = negativeUnit.coord i :=
  Complex.UnitVector.equivUnitEuclideanSphere_apply_coord negativeUnit i

private theorem negativeSphere_coordinates :
    WithLp.ofLp negativeSphere.val = negativeUnit.coord := by
  funext i
  exact negativeSphere_coord i

example :
    negativeSphere.val = (!₂[3 * Complex.I / 5, -4 / 5] :
      EuclideanSpace ℂ (Fin 2)) ∧
      ((Complex.UnitVector.equivUnitEuclideanSphere (Fin 2)).symm
        negativeSphere).coord = negativeUnit.coord := by
  constructor
  · ext i
    rw [negativeSphere_coord]
    fin_cases i <;> simp [negativeUnit]
  · funext i
    rw [Complex.UnitVector.equivUnitEuclideanSphere_symm_apply_coord]
    exact negativeSphere_coord i

example : ‖negativeSphere.val‖ = 1 ∧
    star (WithLp.ofLp negativeSphere.val) ⬝ᵥ
        (B *ᵥ WithLp.ofLp negativeSphere.val) = (-24 / 25 : ℂ) ∧
      ¬ B.PosSemidef := by
  refine ⟨mem_sphere_zero_iff_norm.mp negativeSphere.property, ?_, ?_⟩
  · rw [negativeSphere_coordinates]
    exact negative_value
  · apply (Matrix.not_posSemidef_iff_exists_unitEuclideanSphere_neg hermitian_B).2
    refine ⟨negativeSphere, ?_⟩
    rw [negativeSphere_coordinates, negative_value, Complex.neg_iff]
    norm_num

example : IsEmpty (Complex.UnitVector (Fin 0)) := by
  refine ⟨fun u => ?_⟩
  let x := Complex.UnitVector.equivUnitEuclideanSphere (Fin 0) u
  have hnorm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hzero : x.val = 0 := Subsingleton.elim _ _
  have hzero_norm : ‖x.val‖ = 0 := norm_eq_zero.mpr hzero
  exact zero_ne_one (hzero_norm.symm.trans hnorm)

end NonrealFiniteGeometry
