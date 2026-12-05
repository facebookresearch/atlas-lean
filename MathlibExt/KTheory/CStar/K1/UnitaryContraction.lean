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

public import MathlibExt.KTheory.CStar.Projection.HalmosPath
public import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.Map
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Finite unitary contraction and projection loops

For a unitary matrix `v` over a unital C-star algebra, the path
`R(θ) diag(v,I) R(-θ) diag(I,v*)`, with `θ = πt/2`, goes from `diag(v,v*)`
to the identity. The rotations are scalar matrices mapped by the coefficient
algebra homomorphism. Continuity uses the existing C-star matrix norm.

Conjugating the reference projection `diag(I,0)` by this path gives a
projection loop based at the same reference at both endpoints. These are
explicit finite operators and continuous paths. The coefficient algebra may
be zero, and every finite matrix size, including zero, is allowed.

## References

M. Rørdam, F. Larsen and N. Laustsen,
*An Introduction to K-Theory for C\*-Algebras*, Chapter 2 (unitary-matrix paths).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace CStarKTheory.UnitaryContraction
universe uA
variable {A : Type uA} [CStarAlgebra A]
local instance coefficientOrder : PartialOrder A := CStarAlgebra.spectralOrder A
local instance coefficientOrderedRing : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A

/-- **Entrywise coefficient homomorphism.** Apply `algebraMap ℂ A` to square complex matrices of
the specified size.
-/
def scalarMatrixHom (m : ℕ) :
    CStarMatrix (Fin m) (Fin m) ℂ →⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) A :=
  CStarMatrix.mapStarAlgHom (StarAlgHom.ofId ℂ A)

/-- **Coefficient block rotation.** Map `[[cos(θ)I,sin(θ)I],[-sin(θ)I,cos(θ)I]]` from complex
matrices into the given coefficient algebra.
-/
def rotation (n : ℕ) (theta : ℝ) :
    CStarMatrix (Fin (n + n)) (Fin (n + n)) A :=
  scalarMatrixHom (n + n) (CStarKTheory.scalarRotation theta n)

/-- **Unitary coefficient rotation.** Each `rotation n θ` is unitary. -/
theorem rotation_unitary (n : ℕ) (theta : ℝ) :
    rotation (A := A) n theta ∈
      unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) A) := by
  apply Unitary.map_mem (scalarMatrixHom (A := A) (n + n))
  exact ⟨(CStarKTheory.scalarRotation_unitary theta n).2,
    (CStarKTheory.scalarRotation_unitary theta n).1⟩

/-- **Blocks of the coefficient rotation.** `rotation n θ=[[cos(θ)I,sin(θ)I],[-sin(θ)I,cos(θ)I]]`.
-/
theorem rotation_blocks (n : ℕ) (theta : ℝ) :
    rotation (A := A) n theta =
      CStarKTheory.blockMatrix
        ((Real.cos theta : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) A))
        ((Real.sin theta : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) A))
        (((-Real.sin theta : ℝ) : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) A))
        ((Real.cos theta : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) A)) := by
  apply CStarMatrix.ext
  intro i j
  change algebraMap ℂ A ((CStarKTheory.scalarRotation theta n) i j) = _
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).surjective j
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp only [CStarKTheory.scalarRotation, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, ← Fin.natAdd_eq_addNat,
      CStarKTheory.blockMatrix_castAdd_castAdd, CStarKTheory.blockMatrix_castAdd_natAdd,
      CStarKTheory.blockMatrix_natAdd_castAdd, CStarKTheory.blockMatrix_natAdd_natAdd,
      CStarMatrix.smul_apply, CStarMatrix.one_apply]
    by_cases h : i = j <;>
      simp only [h, if_true, if_false, smul_zero, smul_eq_mul, mul_one,
        Algebra.algebraMap_eq_smul_one, mul_zero, zero_smul]

/-- **Zero-angle rotation.** `rotation n 0=I`. -/
theorem rotation_zero (n : ℕ) : rotation (A := A) n 0 = 1 := by
  rw [rotation, CStarKTheory.scalarRotation_zero, map_one]

/-- **Positive quarter-turn.** `rotation n (π/2)=[[0,I],[-I,0]]`. -/
theorem rotation_pi_div_two (n : ℕ) :
    rotation (A := A) n (Real.pi / 2) =
      CStarKTheory.blockMatrix (0 : CStarMatrix (Fin n) (Fin n) A) 1 (-1) 0 := by
  rw [rotation_blocks]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
    zero_smul, one_smul, neg_smul]

/-- **Negative quarter-turn.** `rotation n (-π/2)=[[0,-I],[I,0]]`. -/
theorem rotation_neg_pi_div_two (n : ℕ) :
    rotation (A := A) n (-(Real.pi / 2)) =
      CStarKTheory.blockMatrix (0 : CStarMatrix (Fin n) (Fin n) A) (-1) 1 0 := by
  rw [rotation_blocks]
  simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
    neg_neg, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
    zero_smul, one_smul, neg_smul]

/-- **Norm-continuous rotations.** For fixed `n`, the map `θ↦rotation n θ` is continuous in the
C-star matrix norm.
-/
theorem continuous_rotation (n : ℕ) : Continuous (rotation (A := A) n) := by
  change Continuous
    ((CStarMatrix.ofMatrixL (m := Fin (n + n)) (n := Fin (n + n)) (A := A)) ∘
      fun theta => CStarMatrix.ofMatrix.symm (rotation (A := A) n theta))
  let e : Matrix (Fin (n + n)) (Fin (n + n)) A ≃L[ℂ]
      CStarMatrix (Fin (n + n)) (Fin (n + n)) A := CStarMatrix.ofMatrixL
  apply e.continuous.comp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).surjective j
  rcases i with i | i <;> rcases j with j | j
  · simpa only [rotation_blocks, CStarMatrix.ofMatrix_symm_apply,
      finSumFinEquiv_apply_left,
      CStarKTheory.blockMatrix_castAdd_castAdd, CStarMatrix.smul_apply,
      Pi.smul_def', Function.comp_apply] using
      (Complex.continuous_ofReal.comp Real.continuous_cos).smul
        (continuous_const : Continuous (fun _ : ℝ =>
          (1 : CStarMatrix (Fin n) (Fin n) A) i j))
  · simpa only [rotation_blocks, CStarMatrix.ofMatrix_symm_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      ← Fin.natAdd_eq_addNat, CStarKTheory.blockMatrix_castAdd_natAdd,
      CStarMatrix.smul_apply,
      Pi.smul_def', Function.comp_apply] using
      (Complex.continuous_ofReal.comp Real.continuous_sin).smul
        (continuous_const : Continuous (fun _ : ℝ =>
          (1 : CStarMatrix (Fin n) (Fin n) A) i j))
  · simpa only [rotation_blocks, CStarMatrix.ofMatrix_symm_apply,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      ← Fin.natAdd_eq_addNat, CStarKTheory.blockMatrix_natAdd_castAdd,
      CStarMatrix.smul_apply,
      Pi.smul_def', Function.comp_apply, Pi.neg_apply] using
      (Complex.continuous_ofReal.comp Real.continuous_sin.neg).smul
        (continuous_const : Continuous (fun _ : ℝ =>
          (1 : CStarMatrix (Fin n) (Fin n) A) i j))
  · simpa only [rotation_blocks, CStarMatrix.ofMatrix_symm_apply,
      finSumFinEquiv_apply_right, ← Fin.natAdd_eq_addNat,
      CStarKTheory.blockMatrix_natAdd_natAdd, CStarMatrix.smul_apply,
      Pi.smul_def', Function.comp_apply] using
      (Complex.continuous_ofReal.comp Real.continuous_cos).smul
        (continuous_const : Continuous (fun _ : ℝ =>
          (1 : CStarMatrix (Fin n) (Fin n) A) i j))

/-- **Finite unitary contraction.** For a unitary `v`, `U_v(θ)=R(θ) diag(v,I) R(-θ) diag(I,v*)`. -/
def matrixValue {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A)) (theta : ℝ) :
    CStarMatrix (Fin (n + n)) (Fin (n + n)) A :=
  (rotation n theta *
      CStarKTheory.blockDiagonal v (1 : CStarMatrix (Fin n) (Fin n) A) *
    rotation n (-theta)) *
      CStarKTheory.blockDiagonal (1 : CStarMatrix (Fin n) (Fin n) A) (star v)

/-- **Unitarity along the contraction.** `matrixValue v θ` is unitary for every real `θ`. -/
theorem matrixValue_unitary {n : ℕ}
    (v : unitary (CStarMatrix (Fin n) (Fin n) A)) (theta : ℝ) :
    matrixValue v theta ∈ unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) A) := by
  have hv : (v : CStarMatrix (Fin n) (Fin n) A) * star v = 1 ∧
      star (v : CStarMatrix (Fin n) (Fin n) A) * v = 1 :=
    ⟨Unitary.coe_mul_star_self v, Unitary.coe_star_mul_self v⟩
  have hD : CStarKTheory.blockDiagonal (v : CStarMatrix (Fin n) (Fin n) A) 1 ∈
      unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) A) := by
    have h := CStarKTheory.unitary_blockDiagonal hv CStarKTheory.unitary_one
    exact ⟨h.2, h.1⟩
  have hE : CStarKTheory.blockDiagonal 1 (star (v : CStarMatrix (Fin n) (Fin n) A)) ∈
      unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) A) := by
    have h := CStarKTheory.unitary_blockDiagonal CStarKTheory.unitary_one
      (CStarKTheory.unitary_star hv)
    exact ⟨h.2, h.1⟩
  change (rotation n theta * CStarKTheory.blockDiagonal v 1 * rotation n (-theta)) *
    CStarKTheory.blockDiagonal 1 (star (v : CStarMatrix (Fin n) (Fin n) A)) ∈ _
  exact (unitary _).mul_mem
    ((unitary _).mul_mem ((unitary _).mul_mem (rotation_unitary n theta) hD)
      (rotation_unitary n (-theta))) hE

/-- **Norm continuity of the contraction.** For fixed unitary `v`, the map `θ↦matrixValue v θ` is
continuous.
-/
theorem continuous_matrixValue {n : ℕ}
    (v : unitary (CStarMatrix (Fin n) (Fin n) A)) : Continuous (matrixValue v) :=
  (((continuous_rotation n).mul continuous_const).mul
    ((continuous_rotation n).comp continuous_neg)).mul continuous_const

/-- **Initial contraction matrix.** `matrixValue v 0=diag(v,v*)`. -/
theorem matrixValue_zero {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    matrixValue v 0 = CStarKTheory.blockDiagonal (v : CStarMatrix (Fin n) (Fin n) A)
      (star (v : CStarMatrix (Fin n) (Fin n) A)) := by
  simp only [matrixValue, neg_zero, rotation_zero, one_mul, mul_one,
    CStarKTheory.blockDiagonal_mul]

/-- **Terminal contraction matrix.** `matrixValue v (π/2)=I`. -/
theorem matrixValue_pi_div_two {n : ℕ}
    (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    matrixValue v (Real.pi / 2) = 1 := by
  rw [matrixValue, rotation_pi_div_two, rotation_neg_pi_div_two]
  simp only [CStarKTheory.blockDiagonal_eq_blockMatrix, CStarKTheory.blockMatrix_mul,
    zero_mul, mul_zero, one_mul, mul_one, neg_mul, mul_neg, neg_neg, neg_zero, zero_add,
    add_zero, Unitary.mul_star_self_of_mem v.prop, Unitary.coe_star_mul_self,
    CStarKTheory.blockMatrix_one]

/-- **Interval-parametrized contraction.** The continuous unitary path is `t↦matrixValue v (πt/2)`.
-/
def path {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    C(unitInterval, unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) A)) where
  toFun t := ⟨matrixValue v (Real.pi * (t : ℝ) / 2), matrixValue_unitary _ _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_matrixValue v).comp
      ((continuous_const.mul continuous_subtype_val).div_const 2)

/-- **Value of the interval path.** `path v t=matrixValue v (πt/2)` as an underlying matrix. -/
theorem path_apply {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A))
    (t : unitInterval) :
    (path v t : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) =
      matrixValue v (Real.pi * (t : ℝ) / 2) := rfl

/-- **Initial interval value.** `path v 0=diag(v,v*)`. -/
theorem path_zero {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    (path v 0 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) =
      CStarKTheory.blockDiagonal (v : CStarMatrix (Fin n) (Fin n) A)
        (star (v : CStarMatrix (Fin n) (Fin n) A)) := by
  rw [path_apply]
  change matrixValue v (Real.pi * (0 : ℝ) / 2) = _
  simp only [mul_zero, zero_div, matrixValue_zero]

/-- **Terminal interval value.** `path v 1=I`, including size zero. -/
theorem path_one {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    (path v 1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) = 1 := by
  rw [path_apply]
  change matrixValue v (Real.pi * (1 : ℝ) / 2) = 1
  simpa only [mul_one] using matrixValue_pi_div_two v

/-- **Reference projection.** `reference n=diag(I_n,0_n)`. -/
def reference (n : ℕ) : CStarMatrix (Fin (n + n)) (Fin (n + n)) A :=
  CStarKTheory.blockDiagonal (1 : CStarMatrix (Fin n) (Fin n) A) 0

/-- **Reference projection identities.** `reference n` is a selfadjoint idempotent. -/
theorem reference_isStarProjection (n : ℕ) : IsStarProjection (reference (A := A) n) :=
  CStarKTheory.isStarProjection_blockDiagonal (IsStarProjection.one _) (IsStarProjection.zero _)

/-- **Scalar entries of the reference.** The reference over `A` is obtained entrywise from its
complex counterpart by `algebraMap ℂ A`.
-/
theorem reference_entry (n : ℕ) (i j : Fin (n + n)) :
    reference (A := A) n i j =
      algebraMap ℂ A ((CStarKTheory.blockDiagonal
        (1 : CStarMatrix (Fin n) (Fin n) ℂ) 0) i j) := by
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).surjective j
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp only [reference, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      ← Fin.natAdd_eq_addNat, CStarKTheory.blockDiagonal_castAdd_castAdd,
      CStarKTheory.blockDiagonal_castAdd_natAdd, CStarKTheory.blockDiagonal_natAdd_castAdd,
      CStarKTheory.blockDiagonal_natAdd_natAdd, CStarMatrix.one_apply, CStarMatrix.zero_apply]
    by_cases h : i = j <;> simp only [h, if_true, if_false, map_one, map_zero]

/-- **Conjugated projection loop.** For `U(t)=path v t` and `P=reference n`, define
`L_v(t)=U(t)PU(t)*`.
-/
def projectionLoop {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    C(unitInterval, CStarMatrix (Fin (n + n)) (Fin (n + n)) A) where
  toFun t := (path v t : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) *
      reference n * star (path v t : CStarMatrix (Fin (n + n)) (Fin (n + n)) A)
  continuous_toFun := by
    have h := (path v).continuous.subtype_val
    exact (h.mul continuous_const).mul h.star

/-- **Projection property along the loop.** Every `L_v(t)` is a selfadjoint idempotent. -/
theorem projectionLoop_isStarProjection {n : ℕ}
    (v : unitary (CStarMatrix (Fin n) (Fin n) A)) (t : unitInterval) :
    IsStarProjection (projectionLoop v t) :=
  CStarKTheory.isStarProjection_unitary_conj (reference_isStarProjection n)
    (Unitary.coe_star_mul_self (path v t))

/-- **Loop endpoints.** `L_v(0)=L_v(1)=reference n`. -/
theorem projectionLoop_endpoints {n : ℕ}
    (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    projectionLoop v 0 = reference n ∧ projectionLoop v 1 = reference n := by
  constructor
  · change (path v 0 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) *
      reference n * star (path v 0 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) = _
    rw [path_zero]
    have hstar :
        star (CStarKTheory.blockDiagonal (v : CStarMatrix (Fin n) (Fin n) A)
          (star (v : CStarMatrix (Fin n) (Fin n) A))) =
          CStarKTheory.blockDiagonal (star (v : CStarMatrix (Fin n) (Fin n) A)) v := by
      simpa only [← CStarMatrix.star_eq_conjTranspose, star_star] using
        (CStarKTheory.blockDiagonal_conjTranspose
          (v : CStarMatrix (Fin n) (Fin n) A)
          (star (v : CStarMatrix (Fin n) (Fin n) A)))
    simp only [reference, hstar,
      CStarKTheory.blockDiagonal_mul, one_mul, mul_zero, zero_mul,
      Unitary.mul_star_self_of_mem v.prop, mul_one, star_one, star_star]
  · change (path v 1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) *
      reference n * star (path v 1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) = _
    rw [path_one, star_one, one_mul, mul_one]

/-- **Vanishing endpoint differences.** `L_v(0)-reference n=L_v(1)-reference n=0`. -/
theorem projectionLoop_sub_reference_endpoints {n : ℕ}
    (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    projectionLoop v 0 - reference n = 0 ∧ projectionLoop v 1 - reference n = 0 := by
  exact ⟨sub_eq_zero.mpr (projectionLoop_endpoints v).1,
    sub_eq_zero.mpr (projectionLoop_endpoints v).2⟩

end CStarKTheory.UnitaryContraction

