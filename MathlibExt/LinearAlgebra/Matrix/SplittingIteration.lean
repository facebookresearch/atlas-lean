/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Splitting
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Stationary splitting iteration

A decomposition `A = M - N` with `M` nonsingular turns the equation `A x = b` into an
affine iteration. Only `M`, not `A`, must be invertible. A convergent orbit solves the system;
convergence itself is a separate question.

## References

* J. Demmel, *Math 221: Applied Numerical Linear Algebra*, Berkeley, Fall 2024,
  [Lecture 12, Splitting Methods](https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt).
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., §§4.1.2, 4.2.
-/

@[expose] public section

open scoped Matrix Topology
open Filter Function

namespace Matrix.Splitting

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {A : Matrix ι ι K} (s : Splitting A)

/-- One stationary splitting iteration for `A x = b`: send `x` to `M⁻¹ N x + M⁻¹ b`. Starting
from any vector, repeatedly applying this map gives the splitting iterates. -/
noncomputable def step (b x : ι → K) : ι → K := s.iterationMatrix *ᵥ x + s.left⁻¹ *ᵥ b

/-- The updated vector is obtained by solving `M y = N x + b`. -/
theorem left_mulVec_step (b x : ι → K) : s.left *ᵥ s.step b x = s.right *ᵥ x + b := by
  simp only [step, iterationMatrix, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc,
    s.left.mul_nonsing_inv s.isUnit_left_det, Matrix.one_mul, one_mulVec]

/-- Fixed points of the affine sweep are precisely solutions, even when `A` is singular. -/
theorem isFixedPt_iff (b x : ι → K) : IsFixedPt (s.step b) x ↔ A *ᵥ x = b := by
  have h := (s.left.mulVec_injective_of_isUnit
    (s.left.isUnit_iff_isUnit_det.mpr s.isUnit_left_det)).eq_iff
    (a := s.step b x) (b := x)
  change s.step b x = x ↔ _
  rw [← h, s.left_mulVec_step]
  calc s.right *ᵥ x + b = s.left *ᵥ x ↔ s.left *ᵥ x - s.right *ᵥ x = b := by
         rw [sub_eq_iff_eq_add', eq_comm]
       _ ↔ A *ᵥ x = b := by rw [← sub_mulVec, s.sub_eq]

/-- The fixed-point test is equivalently the vanishing of the residual `b - A x`. -/
theorem isFixedPt_iff_residual_eq_zero (b x : ι → K) :
    IsFixedPt (s.step b) x ↔ b - A *ᵥ x = 0 := by
  rw [s.isFixedPt_iff, sub_eq_zero, eq_comm]

/-- A sweep adds the preconditioned residual to the old vector. -/
theorem step_eq_add_residual (b x : ι → K) : s.step b x = x + s.left⁻¹ *ᵥ (b - A *ᵥ x) := by
  rw [step, s.iterationMatrix_eq, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec]
  abel

/-- Fixed points also solve the left-preconditioned system `M⁻¹ A x = M⁻¹ b`, and conversely. -/
theorem isFixedPt_iff_preconditioned (b x : ι → K) :
    IsFixedPt (s.step b) x ↔ (s.left⁻¹ * A) *ᵥ x = s.left⁻¹ *ᵥ b := by
  rw [s.isFixedPt_iff, ← mulVec_mulVec]
  have hinv := s.left⁻¹.isUnit_iff_isUnit_det.mpr (s.left.isUnit_nonsing_inv_det s.isUnit_left_det)
  exact (mulVec_injective_of_isUnit hinv).eq_iff.symm

/-- Any convergent sequence of splitting steps solves the system at its limit. No invertibility
of `A` or contraction hypothesis is needed. -/
theorem mulVec_limit [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {b x : ι → K} {u : ℕ → ι → K} (hu : ∀ k, u (k + 1) = s.step b (u k))
    (hx : Tendsto u atTop (𝓝 x)) : A *ᵥ x = b := by
  have hc : Continuous (s.step b) :=
    (continuous_const.matrix_mulVec continuous_id).add continuous_const
  apply (s.isFixedPt_iff b x).mp
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hx)
  change Tendsto (fun k ↦ s.step b (u k)) atTop (𝓝 x)
  simpa only [← hu] using (tendsto_add_atTop_iff_nat 1).2 hx

end Matrix.Splitting
