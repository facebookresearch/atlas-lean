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

Let `A` be a unital C-star algebra and `v` a unitary in its C-star matrix
algebra of finite size `n`. For `0≤t≤1`, put `θ=πt/2` and let `R_A(θ)` be
the scalar block rotation with entries mapped into `A`. The unitary path
`whiteheadMatrix v θ=R_A(θ) diag(v,I) R_A(-θ) diag(I,v*)` goes from
`diag(v,v*)` to `I`.
Conjugating `diag(I,0)` by this path gives a projection loop with that same
reference projection at both endpoints. The paths are continuous in the
C-star matrix norm topology. The coefficient algebra may be zero and the
finite matrix size `n` may be zero.

## References

B. Blackadar, *K-Theory for Operator Algebras*, second edition (1998),
Proposition 3.4.1 (unitary Whitehead path) and Definition 4.6.1 (projections
and unitary elements).
https://bruceblackadar.com/Mathematics/book6.pdf
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace CStarKTheory.UnitaryContraction
universe uA
variable {A : Type uA} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Interval-parametrized Whitehead contraction.** The path is
`t↦whiteheadMatrix v (πt/2)` in the original coefficient matrix algebra.
-/
def path {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    C(unitInterval, unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) A)) where
  toFun t := ⟨whiteheadMatrix (v : CStarMatrix (Fin n) (Fin n) A)
    (Real.pi * (t : ℝ) / 2), whiteheadMatrix_mem_unitary v.prop _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_whiteheadMatrix (v : CStarMatrix (Fin n) (Fin n) A)).comp
      ((continuous_const.mul continuous_subtype_val).div_const 2)

/-- **Path value.** The underlying matrix is the shared Whitehead formula. -/
theorem path_apply {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A))
    (t : unitInterval) :
    (path v t : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) =
      whiteheadMatrix (v : CStarMatrix (Fin n) (Fin n) A) (Real.pi * (t : ℝ) / 2) := rfl

/-- **Initial path value.** `path v 0=diag(v,v*)`. -/
theorem path_zero {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    (path v 0 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) =
      blockDiagonal (v : CStarMatrix (Fin n) (Fin n) A)
        (star (v : CStarMatrix (Fin n) (Fin n) A)) := by
  rw [path_apply]
  change whiteheadMatrix (v : CStarMatrix (Fin n) (Fin n) A) (Real.pi * (0 : ℝ) / 2) = _
  simp only [mul_zero, zero_div, whiteheadMatrix_zero]

/-- **Terminal path value.** `path v 1=I`, including the empty matrix size. -/
theorem path_one {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    (path v 1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) = 1 := by
  rw [path_apply]
  change whiteheadMatrix (v : CStarMatrix (Fin n) (Fin n) A) (Real.pi * (1 : ℝ) / 2) = 1
  simpa only [mul_one] using whiteheadMatrix_pi_div_two v.prop

/-- **Reference projection.** `reference n=diag(I_n,0_n)`. -/
def reference (n : ℕ) : CStarMatrix (Fin (n + n)) (Fin (n + n)) A :=
  blockDiagonal (1 : CStarMatrix (Fin n) (Fin n) A) 0

/-- **Reference projection property.** -/
theorem reference_isStarProjection (n : ℕ) : IsStarProjection (reference (A := A) n) :=
  isStarProjection_blockDiagonal (IsStarProjection.one _) (IsStarProjection.zero _)

/-- **Reference entries.** Entrywise scalar embedding sends the complex reference to this one. -/
theorem reference_entry (n : ℕ) (i j : Fin (n + n)) :
    reference (A := A) n i j = algebraMap ℂ A
      ((blockDiagonal (1 : CStarMatrix (Fin n) (Fin n) ℂ) 0) i j) := by
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).surjective j
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp only [reference, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      ← Fin.natAdd_eq_addNat, blockDiagonal_castAdd_castAdd,
      blockDiagonal_castAdd_natAdd, blockDiagonal_natAdd_castAdd,
      blockDiagonal_natAdd_natAdd, CStarMatrix.one_apply, CStarMatrix.zero_apply]
    by_cases h : i = j <;> simp only [h, if_true, if_false, map_one, map_zero]

/-- **Projection loop.** Conjugate `reference n` by the actual interval Whitehead path. -/
def projectionLoop {n : ℕ} (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    C(unitInterval, CStarMatrix (Fin (n + n)) (Fin (n + n)) A) where
  toFun t := (path v t : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) *
    reference n * star (path v t : CStarMatrix (Fin (n + n)) (Fin (n + n)) A)
  continuous_toFun := by
    have h := (path v).continuous.subtype_val
    exact (h.mul continuous_const).mul h.star

/-- **Every loop value is a star projection.** Only its left star-isometry identity is used. -/
theorem projectionLoop_isStarProjection {n : ℕ}
    (v : unitary (CStarMatrix (Fin n) (Fin n) A)) (t : unitInterval) :
    IsStarProjection (projectionLoop v t) :=
  isStarProjection_isometry_conj (reference_isStarProjection n)
    (by simpa only [← CStarMatrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self (path v t))

/-- **Loop endpoints.** Both endpoints equal `reference n`. -/
theorem projectionLoop_endpoints {n : ℕ}
    (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    projectionLoop v 0 = reference n ∧ projectionLoop v 1 = reference n := by
  constructor
  · change (path v 0 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) * reference n *
      star (path v 0 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) = _
    rw [path_zero]
    have hstar : star (blockDiagonal (v : CStarMatrix (Fin n) (Fin n) A)
        (star (v : CStarMatrix (Fin n) (Fin n) A))) =
        blockDiagonal (star (v : CStarMatrix (Fin n) (Fin n) A)) v := by
      simpa only [← CStarMatrix.star_eq_conjTranspose, star_star] using
        (blockDiagonal_conjTranspose (v : CStarMatrix (Fin n) (Fin n) A)
          (star (v : CStarMatrix (Fin n) (Fin n) A)))
    simp only [reference, hstar, blockDiagonal_mul, one_mul, mul_zero, zero_mul,
      Unitary.mul_star_self_of_mem v.prop, mul_one, star_one, star_star]
  · change (path v 1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) * reference n *
      star (path v 1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) A) = _
    rw [path_one, star_one, one_mul, mul_one]

/-- **Vanishing endpoint differences.** -/
theorem projectionLoop_sub_reference_endpoints {n : ℕ}
    (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    projectionLoop v 0 - reference n = 0 ∧ projectionLoop v 1 - reference n = 0 :=
  ⟨sub_eq_zero.mpr (projectionLoop_endpoints v).1,
    sub_eq_zero.mpr (projectionLoop_endpoints v).2⟩

end CStarKTheory.UnitaryContraction
