/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Instances.Matrix

/-!
# Nonnegative least squares

For a finite real matrix, minimize the Euclidean distance from a target to the image of the
nonnegative orthant. A feasible exact fit is a minimizer. For a square matrix with nonnegative
entries and unit diagonal, the residual sublevel set through zero is bounded, which gives an
existence proof without a rank assumption.
-/

@[expose] public section

namespace MathlibExt.Analysis.Optimization.NonnegativeLeastSquares

open Matrix

variable {m n : ℕ}

/-- For a real `m × n` matrix `K`, target `t` and coefficient vector `x`, the residual norm is
`‖K x − t‖₂ = √(∑ i, ((K x)ᵢ − tᵢ)²)`. -/
noncomputable def residualNorm (K : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (K *ᵥ x - t)‖

/-- For a real `m × n` matrix `K` and target `t`, `IsSolution K t x` means `x ≥ 0` entrywise
and `‖K x − t‖₂ ≤ ‖K y − t‖₂` for every entrywise nonnegative `y`. -/
def IsSolution (K : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  0 ≤ x ∧ IsMinOn (residualNorm K t) (Set.Ici 0) x

/-- If `x ≥ 0` entrywise and `K x = t`, then `x` minimizes `‖K y − t‖₂` over `y ≥ 0`. -/
theorem isSolution_of_exact {K : Matrix (Fin m) (Fin n) ℝ} {t : Fin m → ℝ} {x : Fin n → ℝ}
    (hx : 0 ≤ x) (hfit : K *ᵥ x = t) : IsSolution K t x := by
  refine ⟨hx, isMinOn_iff.mpr fun y _ ↦ ?_⟩
  simp [residualNorm, hfit]

private theorem le_mulVec_of_nonneg_unit_diag {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hd : ∀ i, K i i = 1) {x : Fin n → ℝ} (hx : 0 ≤ x) (i : Fin n) :
    x i ≤ (K *ᵥ x) i := by
  calc
    x i = K i i * x i := by rw [hd, one_mul]
    _ ≤ ∑ j, K i j * x j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hK i j) (hx j)) (Finset.mem_univ i)

/-- If `K` is a square real matrix with `0 ≤ K i j` for all `i, j` and `K i i = 1` for all `i`,
then for every target `t` there is an `x ≥ 0` minimizing `‖K x − t‖₂` over the nonnegative
orthant. No invertibility or uniqueness is assumed. -/
theorem exists_solution_of_nonneg_unit_diag (K : Matrix (Fin n) (Fin n) ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hd : ∀ i, K i i = 1) (t : Fin n → ℝ) : ∃ x, IsSolution K t x := by
  let u : Fin n → ℝ := fun i ↦ |t i| + residualNorm K t 0
  have hzero : (0 : Fin n → ℝ) ∈ Set.Icc 0 u :=
    ⟨le_rfl, fun i ↦ add_nonneg (abs_nonneg _) (norm_nonneg _)⟩
  have hc : Continuous (residualNorm K t) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      ((continuous_const.matrix_mulVec continuous_id).sub continuous_const)).norm
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hzero⟩ hc.continuousOn
  refine ⟨x, hx.1, isMinOn_iff.mpr fun y hy ↦ ?_⟩
  by_cases hr : residualNorm K t y ≤ residualNorm K t 0
  · apply isMinOn_iff.mp hmin y
    refine ⟨hy, fun i ↦ ?_⟩
    have hcoord : (K *ᵥ y) i - t i ≤ residualNorm K t y :=
      (Real.le_norm_self _).trans (PiLp.norm_apply_le (WithLp.toLp 2 (K *ᵥ y - t)) i)
    have hdiag := le_mulVec_of_nonneg_unit_diag hK hd hy i
    change y i ≤ |t i| + residualNorm K t 0
    linarith [le_abs_self (t i)]
  · exact (isMinOn_iff.mp hmin 0 hzero).trans (le_of_not_ge hr)

end MathlibExt.Analysis.Optimization.NonnegativeLeastSquares
