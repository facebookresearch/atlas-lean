/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.QuaternionRotation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Six parameters for a proper Euclidean displacement

Three coordinates give a unit quaternion by inverse stereographic projection from `−1` on
the unit three-sphere. Left multiplication applies this incremental rotation to the current
orientation, and three further coordinates add translation. Thus zero coordinates recover the
current pose. Every resulting linear part has determinant one. No global injectivity claim
is made for the rotation parameters.
-/

@[expose] public section

open Matrix WithLp Quaternion

namespace MathlibExt.Geometry.Euclidean.ProperMotion

/-- Real Euclidean three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean parameter space, with three rotation and three translation coordinates. -/
abbrev Parameters := EuclideanSpace ℝ (Fin 6)

/-- A unit quaternion orientation and a translation. Unit quaternions encode proper rotations,
not reflections. -/
structure Pose where
  /-- The quaternion encoding the current orientation. -/
  orientation : ℍ
  /-- The rotation quaternion has unit norm. -/
  unit_orientation : ‖orientation‖ = 1
  /-- The current translation. -/
  offset : Space

/-- Identity orientation and zero translation. -/
noncomputable def Pose.identity : Pose := ⟨1, norm_one, 0⟩

/-- Sum of squares of the first three coordinates. -/
noncomputable def rotationRadiusSq (x : Parameters) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- The inverse stereographic unit quaternion with real part `(1 − r)/(1 + r)` and imaginary
coordinates `2 xᵢ/(1 + r)`, where `r` is `rotationRadiusSq x`. It is one at zero parameters. -/
noncomputable def incrementQuaternion (x : Parameters) : ℍ :=
  ⟨(1 - rotationRadiusSq x) / (1 + rotationRadiusSq x),
   2 * x 0 / (1 + rotationRadiusSq x),
   2 * x 1 / (1 + rotationRadiusSq x),
   2 * x 2 / (1 + rotationRadiusSq x)⟩

private theorem radius_nonneg (x : Parameters) : 0 ≤ rotationRadiusSq x := by
  unfold rotationRadiusSq; positivity

/-- The explicit stereographic quaternion has unit norm at every parameter. -/
theorem norm_incrementQuaternion (x : Parameters) : ‖incrementQuaternion x‖ = 1 := by
  have hden : 1 + rotationRadiusSq x ≠ 0 := by linarith [radius_nonneg x]
  have h : Quaternion.normSq (incrementQuaternion x) = 1 := by
    unfold incrementQuaternion
    rw [Quaternion.normSq_def']
    dsimp only
    field_simp [hden]
    unfold rotationRadiusSq
    ring
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (incrementQuaternion x)]

@[simp] theorem incrementQuaternion_zero : incrementQuaternion 0 = 1 := by
  ext <;> simp [incrementQuaternion, rotationRadiusSq]

/-- The rotation matrix of the pose after applying the incremental quaternion on the left. -/
noncomputable def rotationMatrix (p : Pose) (x : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  QuaternionRotation.rotMatrix (incrementQuaternion x * p.orientation)

/-- Every rotation in this parametrization is proper. -/
theorem rotationMatrix_mem_specialOrthogonal (p : Pose) (x : Parameters) :
    rotationMatrix p x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  apply QuaternionRotation.rotMatrix_mem_specialOrthogonalGroup
  rw [norm_mul, norm_incrementQuaternion, p.unit_orientation, mul_one]

/-- Last three input coordinates, as a translation in three-space. -/
noncomputable def translationIncrement (x : Parameters) : Space := toLp 2 ![x 3, x 4, x 5]

@[simp] theorem translationIncrement_zero : translationIncrement 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- An orthogonal matrix preserves the Euclidean norm in the standard coordinates. -/
theorem norm_toEuclideanLin (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h : Mᵀ * M = 1) (q : Space) : ‖Matrix.toEuclideanLin M q‖ = ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have he : (M *ᵥ q.ofLp) ⬝ᵥ (M *ᵥ q.ofLp) = q.ofLp ⬝ᵥ q.ofLp := by
    rw [← Matrix.dotProduct_transpose_mulVec M q.ofLp (M *ᵥ q.ofLp),
      Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  simpa [Matrix.toLpLin_apply, dotProduct, pow_two] using he

/-- A real orthogonal matrix acting as a linear isometry of three-space. -/
noncomputable def orthogonalIsometry (M : Matrix (Fin 3) (Fin 3) ℝ) (h : Mᵀ * M = 1) :
    Space ≃ₗᵢ[ℝ] Space := by
  let L : Space →ₗᵢ[ℝ] Space := ⟨Matrix.toEuclideanLin M, norm_toEuclideanLin M h⟩
  exact LinearIsometryEquiv.ofSurjective L
    ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp L.injective)

@[simp] theorem orthogonalIsometry_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h : Mᵀ * M = 1) (q : Space) : orthogonalIsometry M h q = toLp 2 (M *ᵥ q.ofLp) := rfl

/-- The actual affine isometry: rotate by the current orientation followed by the increment,
and add the current translation plus the translation increment. -/
noncomputable def displacement (p : Pose) (x : Parameters) : Space ≃ᵃⁱ[ℝ] Space := by
  have h : (rotationMatrix p x)ᵀ * rotationMatrix p x = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff']
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp (rotationMatrix_mem_specialOrthogonal p x)).1
  exact (orthogonalIsometry (rotationMatrix p x) h).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ Space (p.offset + translationIncrement x))

/-- Coordinate formula for the affine isometry used by clients. -/
theorem displacement_apply (p : Pose) (x : Parameters) (q : Space) :
    displacement p x q = (p.offset + translationIncrement x) +
      toLp 2 (rotationMatrix p x *ᵥ q.ofLp) := rfl

/-- At zero parameters the displacement is the given pose. -/
theorem displacement_zero (p : Pose) (q : Space) :
    displacement p 0 q =
      p.offset + toLp 2 (QuaternionRotation.rotMatrix p.orientation *ᵥ q.ofLp) := by
  simp [displacement_apply, rotationMatrix]

private theorem contDiff_coordinate (i : Fin 6) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Parameters => x i) :=
  (EuclideanSpace.proj i : Parameters →L[ℝ] ℝ).contDiff

private theorem contDiff_incrementMatrix_entry (i j : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x => QuaternionRotation.rotMatrix (incrementQuaternion x) i j) := by
  have hr : ContDiff ℝ n rotationRadiusSq :=
    (((contDiff_coordinate (n := n) 0).pow 2).add ((contDiff_coordinate 1).pow 2)).add
      ((contDiff_coordinate 2).pow 2)
  have hden (x : Parameters) : 1 + rotationRadiusSq x ≠ 0 := by linarith [radius_nonneg x]
  have h1 : ContDiff ℝ n (fun _ : Parameters => (1 : ℝ)) := contDiff_const
  have h2 : ContDiff ℝ n (fun _ : Parameters => (2 : ℝ)) := contDiff_const
  have hr' : ContDiff ℝ n (fun x => (incrementQuaternion x).re) :=
    (h1.sub hr).div (h1.add hr) hden
  have hI : ContDiff ℝ n (fun x => (incrementQuaternion x).imI) :=
    (h2.mul (contDiff_coordinate 0)).div (h1.add hr) hden
  have hJ : ContDiff ℝ n (fun x => (incrementQuaternion x).imJ) :=
    (h2.mul (contDiff_coordinate 1)).div (h1.add hr) hden
  have hK : ContDiff ℝ n (fun x => (incrementQuaternion x).imK) :=
    (h2.mul (contDiff_coordinate 2)).div (h1.add hr) hden
  fin_cases i <;> fin_cases j <;>
    simp only [QuaternionRotation.rotMatrix, Matrix.of_apply, QuaternionRotation.imCoords,
      QuaternionRotation.imBasis, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    fun_prop

/-- Each entry of the proper rotation matrix is smooth in the six parameters. -/
theorem contDiff_rotationMatrix_entry (p : Pose) (i j : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x => rotationMatrix p x i j) := by
  simp only [rotationMatrix, QuaternionRotation.rotMatrix_mul, Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (contDiff_incrementMatrix_entry i k).mul contDiff_const

/-- The actual displaced point is smooth, including at a coincident target point. -/
theorem contDiff_displacement (p : Pose) (q : Space) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x => displacement p x q) := by
  have ht : ContDiff ℝ n translationIncrement := by
    unfold translationIncrement
    apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> exact contDiff_coordinate _
  have hr : ContDiff ℝ n (fun x => toLp 2 (rotationMatrix p x *ᵥ q.ofLp)) := by
    apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ n (fun x => ∑ j, rotationMatrix p x i j * q j)
    exact ContDiff.sum fun j _ => (contDiff_rotationMatrix_entry p i j).mul contDiff_const
  simp only [displacement_apply]
  exact (contDiff_const.add ht).add hr

end MathlibExt.Geometry.Euclidean.ProperMotion
