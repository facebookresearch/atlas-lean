/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Canonical
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.NormNum

/-!
# Completely positive maps from finite Gram inequalities

A complex-linear map between nonunital C-star algebras is completely positive
if all its finite coefficient Gram forms are nonnegative. The constructor
preserves the input linear map and uses the canonical source and target orders.
The algebras may be zero, and the finite Gram condition includes size zero.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators CStarAlgebra NNReal

namespace CompletelyPositiveMap

universe uA uB uJ

section MatrixCriterion

variable {B : Type uB} [NonUnitalCStarAlgebra B]
variable {J : Type uJ} [Fintype J]

private local instance matrixCoefficientOrder : PartialOrder B :=
  CStarAlgebra.spectralOrder B

private local instance matrixCoefficientStarOrder : StarOrderedRing B :=
  CStarAlgebra.spectralOrderedRing B

private local instance matrixRealModule : Module ℝ (CStarMatrix J J B) :=
  Module.complexToReal (CStarMatrix J J B)

private local instance matrixRealTower :
    IsScalarTower ℝ (CStarMatrix J J B) (CStarMatrix J J B) :=
  IsScalarTower.complexToReal

private local instance matrixRealCommutes :
    SMulCommClass ℝ (CStarMatrix J J B) (CStarMatrix J J B) :=
  SMulCommClass.complexToReal

/-- The actual coefficient sesquilinear form of the canonical C-star matrix. -/
private def coefficientForm (P : CStarMatrix J J B) (b c : J → B) : B :=
  ∑ i : J, ∑ j : J, star (b i) * P i j * c j

private theorem coefficientForm_add_left (P : CStarMatrix J J B) (b c d : J → B) :
    coefficientForm P (b + c) d = coefficientForm P b d + coefficientForm P c d := by
  simp only [coefficientForm, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

private theorem coefficientForm_add_right (P : CStarMatrix J J B) (b c d : J → B) :
    coefficientForm P b (c + d) = coefficientForm P b c + coefficientForm P b d := by
  simp only [coefficientForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem coefficientForm_smul_left (P : CStarMatrix J J B) (r : ℂ) (b c : J → B) :
    coefficientForm P (r • b) c = star r • coefficientForm P b c := by
  simp only [coefficientForm, Pi.smul_apply, star_smul, smul_mul_assoc, Finset.smul_sum]

private theorem coefficientForm_smul_right (P : CStarMatrix J J B) (r : ℂ) (b c : J → B) :
    coefficientForm P b (r • c) = r • coefficientForm P b c := by
  simp only [coefficientForm, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

private theorem coefficientForm_star (P : CStarMatrix J J B) (b c : J → B) :
    coefficientForm (star P) b c = star (coefficientForm P c b) := by
  classical
  simp only [coefficientForm, CStarMatrix.star_apply, star_sum, star_mul, star_star,
    mul_assoc]
  rw [Finset.sum_comm]

private theorem coefficientForm_sub (P Q : CStarMatrix J J B) (b c : J → B) :
    coefficientForm (P - Q) b c = coefficientForm P b c - coefficientForm Q b c := by
  simp only [coefficientForm, CStarMatrix.sub_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib]

/-- Complex polarization uses the actual coefficients; no unit of B is needed. -/
private theorem coefficientForm_eq_zero_of_diagonal_eq_zero (P : CStarMatrix J J B)
    (h : ∀ b : J → B, coefficientForm P b b = 0) (b c : J → B) :
    coefficientForm P b c = 0 := by
  have hCross : coefficientForm P b c + coefficientForm P c b = 0 := by
    have hAdd := h (b + c)
    simpa only [coefficientForm_add_left, coefficientForm_add_right, h b, h c,
      zero_add, add_zero, add_comm] using hAdd
  have hImag : Complex.I • coefficientForm P b c +
      star Complex.I • coefficientForm P c b = 0 := by
    have hAdd := h (b + Complex.I • c)
    simpa only [coefficientForm_add_left, coefficientForm_add_right,
      coefficientForm_smul_left, coefficientForm_smul_right, h b, h c,
      smul_zero, zero_add, add_zero, add_comm] using hAdd
  have hStarI : star Complex.I = -Complex.I := by simp
  have hDifference : coefficientForm P b c - coefficientForm P c b = 0 := by
    have hScalar : Complex.I •
        (coefficientForm P b c - coefficientForm P c b) = 0 := by
      rw [smul_sub]
      simpa only [sub_eq_add_neg, hStarI, neg_smul] using hImag
    exact (smul_eq_zero.mp hScalar).resolve_left (by
      intro hI
      have hIm := congrArg Complex.im hI
      norm_num at hIm)
  have hEqual := sub_eq_zero.mp hDifference
  have hTwo : (2 : ℂ) • coefficientForm P b c = 0 := by
    simpa only [← hEqual, two_smul] using hCross
  exact (smul_eq_zero.mp hTwo).resolve_left (by norm_num)

/-- Proper-star cancellation recovers all entries, including without coefficient units. -/
private theorem matrix_eq_zero_of_coefficientForm_eq_zero (P : CStarMatrix J J B)
    (h : ∀ b c : J → B, coefficientForm P b c = 0) : P = 0 := by
  classical
  have hEntry (i j : J) (x y : B) : star x * P i j * y = 0 := by
    have hSum : (∑ k : J, star (if k = i then x else 0) * P k j * y) = 0 := by
      simpa [coefficientForm, Pi.single_apply, mul_ite] using
        h (Pi.single i x) (Pi.single j y)
    rw [Finset.sum_eq_single i] at hSum
    · simpa using hSum
    · intro k _ hki
      simp [hki]
    · simp
  apply CStarMatrix.ext
  intro i j
  let u : B := P i j * star (P i j)
  have hSquare : star u * u = 0 := by
    simpa only [u, mul_assoc] using hEntry i j u (star (P i j))
  have hu : u = 0 := star_mul_self_eq_zero.mp hSquare
  exact mul_star_self_eq_zero.mp hu

private theorem matrix_isSelfAdjoint_of_coefficientForm_nonneg (P : CStarMatrix J J B)
    (h : ∀ b : J → B, 0 ≤ coefficientForm P b b) : IsSelfAdjoint P := by
  have hDiagonal (b : J → B) : coefficientForm (P - star P) b b = 0 := by
    rw [coefficientForm_sub, coefficientForm_star, (h b).isSelfAdjoint.star_eq, sub_self]
  have hZero : P - star P = 0 :=
    matrix_eq_zero_of_coefficientForm_eq_zero _
      (coefficientForm_eq_zero_of_diagonal_eq_zero _ hDiagonal)
  exact (sub_eq_zero.mp hZero).symm

/-- Positive canonical matrix diagonals are actual nonnegative coefficients. -/
private theorem matrix_diagonal_nonneg (P : CStarMatrix J J B) (hP : 0 ≤ P) (j : J) :
    0 ≤ P j j := by
  classical
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP
  rw [hS, CStarMatrix.mul_apply]
  simp only [CStarMatrix.star_apply]
  exact Finset.sum_nonneg fun i _ => star_mul_self_nonneg _

/-- A positive canonical finite matrix with zero diagonal is zero, even over nonunital B. -/
private theorem matrix_eq_zero_of_nonneg_of_diagonal_eq_zero (P : CStarMatrix J J B)
    (hP : 0 ≤ P) (hDiagonal : ∀ j : J, P j j = 0) : P = 0 := by
  classical
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP
  have hSZero : S = 0 := by
    apply CStarMatrix.ext
    intro i j
    have hSum : (∑ k : J, star (S k j) * S k j) = 0 := by
      simpa only [hS, CStarMatrix.mul_apply, CStarMatrix.star_apply] using hDiagonal j
    have hTerm : star (S i j) * S i j ≤ 0 := by
      calc
        star (S i j) * S i j ≤ ∑ k : J, star (S k j) * S k j :=
          Finset.single_le_sum (f := fun k : J => star (S k j) * S k j)
            (fun k _ => star_mul_self_nonneg (S k j)) (Finset.mem_univ i)
        _ = 0 := hSum
    exact star_mul_self_eq_zero.mp (le_antisymm hTerm (star_mul_self_nonneg _))
  rw [hS, hSZero, star_zero, zero_mul]

private theorem coefficientForm_column (P Q : CStarMatrix J J B) (k : J) :
    coefficientForm P (fun i => Q i k) (fun i => Q i k) = (star Q * P * Q) k k := by
  classical
  simp only [coefficientForm, CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The canonical negative part is eliminated by the original coefficient tests. -/
private theorem matrix_nonneg_of_coefficientForm_nonneg (P : CStarMatrix J J B)
    (h : ∀ b : J → B, 0 ≤ coefficientForm P b b) : 0 ≤ P := by
  classical
  have hSelf := matrix_isSelfAdjoint_of_coefficientForm_nonneg P h
  let N : CStarMatrix J J B := P⁻
  have hN : 0 ≤ N := CFC.negPart_nonneg P
  have hNStar : star N = N := hN.isSelfAdjoint.star_eq
  have hConjugate : star N * P * N = -(N * N * N) := by
    have hOrthogonal : N * P⁺ = 0 := CFC.negPart_mul_posPart P
    calc
      star N * P * N = N * (P⁺ - N) * N := by
        rw [hNStar]
        exact congrArg (fun Q : CStarMatrix J J B => N * Q * N)
          (CFC.posPart_sub_negPart P hSelf).symm
      _ = -(N * N * N) := by
        rw [mul_sub, sub_mul, hOrthogonal, zero_mul, zero_sub]
  have hCube : 0 ≤ N * N * N := by
    rw [← CFC.nnrpow_three N hN]
    exact CFC.nnrpow_nonneg
  have hCubeDiagonal (k : J) : (N * N * N) k k = 0 := by
    have hTest := h (fun i => N i k)
    rw [coefficientForm_column, hConjugate] at hTest
    change 0 ≤ -((N * N * N) k k) at hTest
    exact le_antisymm (neg_nonneg.mp hTest) (matrix_diagonal_nonneg _ hCube k)
  have hCubeZero : N * N * N = 0 :=
    matrix_eq_zero_of_nonneg_of_diagonal_eq_zero _ hCube hCubeDiagonal
  have hSquare : star (N * N) * (N * N) = 0 := by
    simpa only [star_mul, hNStar, mul_assoc, mul_zero] using
      congrArg (fun Q : CStarMatrix J J B => N * Q) hCubeZero
  have hNN : N * N = 0 := star_mul_self_eq_zero.mp hSquare
  have hNZero : N = 0 := by
    apply star_mul_self_eq_zero.mp
    simpa only [hNStar] using hNN
  exact (CFC.negPart_eq_zero_iff P hSelf).mp hNZero

end MatrixCriterion

variable {A : Type uA} [NonUnitalCStarAlgebra A]
variable {B : Type uB} [NonUnitalCStarAlgebra B]

private theorem coefficientForm_map_star_mul_self
    (phi : A →ₗ[ℂ] B) (k : ℕ) (R : CStarMatrix (Fin k) (Fin k) A) (b : Fin k → B) :
    coefficientForm ((star R * R).map phi) b b =
      ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
        star (b i) * phi (star (R r i) * R r j) * b j := by
  classical
  have hEntry (i j : Fin k) : ((star R * R).map phi) i j =
      ∑ r : Fin k, phi (star (R r i) * R r j) := by
    simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum]
  calc
    coefficientForm ((star R * R).map phi) b b =
        ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k,
          star (b i) * phi (star (R r i) * R r j) * b j := by
      unfold coefficientForm
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hEntry, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k,
        star (b i) * phi (star (R r i) * R r j) * b j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
        star (b i) * phi (star (R r i) * R r j) * b j := Finset.sum_comm

section CanonicalGramCriterion

private local instance gramSourceOrder : PartialOrder A := CStarAlgebra.spectralOrder A

private local instance gramSourceStarOrder : StarOrderedRing A :=
  CStarAlgebra.spectralOrderedRing A

private local instance gramTargetOrder : PartialOrder B := CStarAlgebra.spectralOrder B

private local instance gramTargetStarOrder : StarOrderedRing B :=
  CStarAlgebra.spectralOrderedRing B

private theorem map_nonneg_of_finiteGram
    (phi : A →ₗ[ℂ] B)
    (hGram : ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * phi (star (a i) * a j) * b j)
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A) (hM : 0 ≤ M) :
    0 ≤ M.map phi := by
  let : Module ℝ (CStarMatrix (Fin k) (Fin k) A) :=
    Module.complexToReal (CStarMatrix (Fin k) (Fin k) A)
  let : IsScalarTower ℝ (CStarMatrix (Fin k) (Fin k) A)
      (CStarMatrix (Fin k) (Fin k) A) := IsScalarTower.complexToReal
  let : SMulCommClass ℝ (CStarMatrix (Fin k) (Fin k) A)
      (CStarMatrix (Fin k) (Fin k) A) := SMulCommClass.complexToReal
  apply matrix_nonneg_of_coefficientForm_nonneg (M.map phi)
  intro b
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [hR, coefficientForm_map_star_mul_self]
  exact Finset.sum_nonneg fun r _ => hGram k (fun i => R r i) b

end CanonicalGramCriterion

/-- For nonunital complex C-star algebras A and B, a complex-linear map φ satisfying every finite
Gram inequality ∑ᵢⱼ bᵢ* φ(aᵢ* aⱼ) bⱼ ≥ 0 defines a CP map in canonical spectral orders. Its
linear map is φ; zero algebras and size zero are included. -/
def ofFiniteGram
    (phi : A →ₗ[ℂ] B)
    (hGram : ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      letI : PartialOrder B := CStarAlgebra.spectralOrder B
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * phi (star (a i) * a j) * b j) :
    Canonical A B := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact
    { toLinearMap := phi
      map_cstarMatrix_nonneg' := by
        exact map_nonneg_of_finiteGram phi hGram }

/-- For nonunital complex C-star algebras A and B, let φ : A → B be complex-linear and satisfy all
finite Gram inequalities. The underlying linear map of the resulting canonical CP map is
exactly φ. -/
@[simp]
theorem ofFiniteGram_toLinearMap
    (phi : A →ₗ[ℂ] B)
    (hGram : ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      letI : PartialOrder B := CStarAlgebra.spectralOrder B
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * phi (star (a i) * a j) * b j) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    letI : PartialOrder B := CStarAlgebra.spectralOrder B
    letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    (ofFiniteGram phi hGram).toLinearMap = phi := rfl

/-- For nonunital complex C-star algebras A and B, a complex-linear map φ satisfying all finite
Gram inequalities, and any a ∈ A, the resulting canonical CP map evaluates to φ(a). -/
@[simp]
theorem ofFiniteGram_apply
    (phi : A →ₗ[ℂ] B)
    (hGram : ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      letI : PartialOrder B := CStarAlgebra.spectralOrder B
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * phi (star (a i) * a j) * b j)
    (a : A) : ofFiniteGram phi hGram a = phi a := rfl

end CompletelyPositiveMap
