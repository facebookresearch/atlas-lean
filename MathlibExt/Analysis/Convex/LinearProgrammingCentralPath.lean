/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The logarithmic barrier for a linear program

The model is `min cᵀx` on `Ax = b, x ≥ 0`; the barrier is minimized over the positive feasible
points. The central-path equations furnish a certificate of strict minimization. The certificate
below does not require full row rank, which is relevant to uniqueness of the dual multiplier.
-/

open Matrix
open scoped BigOperators

namespace MathlibExt.Analysis.LPBarrier

variable {ι κ : Type*} [Fintype κ]

/-- The positive feasible points of the equality-constrained linear program: `Ax = b` and `x > 0`
coordinatewise. -/
def positiveFeasible (A : Matrix ι κ ℝ) (b : ι → ℝ) : Set (κ → ℝ) :=
  {x | A *ᵥ x = b ∧ ∀ j, 0 < x j}

/-- A point is in the barrier domain exactly when it satisfies the equality constraint and all
coordinates are strictly positive. -/
theorem mem_positiveFeasible_iff {A : Matrix ι κ ℝ} {b : ι → ℝ} {x : κ → ℝ} :
    x ∈ positiveFeasible A b ↔ A *ᵥ x = b ∧ ∀ j, 0 < x j :=
  Iff.rfl

/-- The objective `cᵀx - μ ∑ j, log (x j)` of the logarithmic-barrier subproblem. It uses Mathlib's
total real logarithm; the minimization domain is `positiveFeasible A b`. -/
noncomputable def objective (c : κ → ℝ) (μ : ℝ) (x : κ → ℝ) : ℝ :=
  c ⬝ᵥ x - μ * ∑ j, Real.log (x j)

/-- Evaluate the barrier objective as its linear term minus the parameter times the sum of
coordinate logarithms. -/
theorem objective_eq (c : κ → ℝ) (μ : ℝ) (x : κ → ℝ) :
    objective c μ x = c ⬝ᵥ x - μ * ∑ j, Real.log (x j) :=
  rfl

variable [Fintype ι]

/-- Suppose `Ax = Az = b` and every coordinate of `x` and `z` is strictly positive. Given dual
stationarity `Aᵀy + s = c` and complementarity `xⱼsⱼ = μ`, the objective gap is the sum of the
scalar gaps `t - 1 - log t` at `t = zⱼ/xⱼ`, scaled by `μ`. The identity does not require `μ > 0`. -/
theorem objective_sub_eq_sum_of_certificate {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ}
    {μ : ℝ} {x z s : κ → ℝ} {y : ι → ℝ}
    (hx : x ∈ positiveFeasible A b) (hz : z ∈ positiveFeasible A b)
    (hdual : Aᵀ *ᵥ y + s = c) (hcomp : ∀ j, x j * s j = μ) :
    objective c μ z - objective c μ x = μ * ∑ j,
      (z j / x j - 1 - Real.log (z j / x j)) := by
  obtain ⟨hxEq, hxPos⟩ := mem_positiveFeasible_iff.mp hx
  obtain ⟨hzEq, hzPos⟩ := mem_positiveFeasible_iff.mp hz
  have hlinear : c ⬝ᵥ (z - x) = μ * ∑ j, (z j / x j - 1) := by
    rw [← hdual, add_dotProduct, dotProduct_comm (Aᵀ *ᵥ y) (z - x),
      Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_sub, hzEq, hxEq, sub_self,
      dotProduct_zero, zero_add, Finset.mul_sum]
    unfold dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    change s j * (z j - x j) = μ * (z j / x j - 1)
    rw [← hcomp j]
    field_simp [ne_of_gt (hxPos j)]
  have hlog : (∑ j, Real.log (z j)) - (∑ j, Real.log (x j)) =
      ∑ j, Real.log (z j / x j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (Real.log_div (ne_of_gt (hzPos j)) (ne_of_gt (hxPos j))).symm
  calc
    _ = c ⬝ᵥ (z - x) - μ * ((∑ j, Real.log (z j)) - (∑ j, Real.log (x j))) := by
      simp only [objective_eq, dotProduct_sub]
      ring
    _ = _ := by
      simp only [hlinear, hlog, Finset.sum_sub_distrib, mul_sub]

/-- At a positive parameter, the barrier objective is strictly smaller at a primal point satisfying
stationarity and complementarity than at any other positive feasible point. -/
theorem objective_lt_of_certificate {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ}
    {μ : ℝ} {x z s : κ → ℝ} {y : ι → ℝ}
    (hμ : 0 < μ) (hx : x ∈ positiveFeasible A b) (hz : z ∈ positiveFeasible A b)
    (hdual : Aᵀ *ᵥ y + s = c) (hcomp : ∀ j, x j * s j = μ) (hne : z ≠ x) :
    objective c μ x < objective c μ z := by
  have hxPos := (mem_positiveFeasible_iff.mp hx).2
  have hzPos := (mem_positiveFeasible_iff.mp hz).2
  have hratio (j : κ) : 0 < z j / x j := div_pos (hzPos j) (hxPos j)
  have hcoord : ∃ j, z j ≠ x j := by
    by_contra h
    apply hne
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨i, hi⟩ := hcoord
  have hi' : z i / x i ≠ 1 := by
    intro h
    apply hi
    simpa only [one_mul] using (div_eq_iff (ne_of_gt (hxPos i))).mp h
  have hsum : 0 < ∑ j, (z j / x j - 1 - Real.log (z j / x j)) :=
    Finset.sum_pos' (fun j _ => sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hratio j)))
      ⟨i, Finset.mem_univ i, sub_pos.mpr (Real.log_lt_sub_one_of_pos (hratio i) hi')⟩
  apply sub_pos.mp
  rw [objective_sub_eq_sum_of_certificate hx hz hdual hcomp]
  exact mul_pos hμ hsum

/-- At a positive parameter, the certified point `x` minimizes the barrier on the positive
feasible set. Any positive feasible minimizer equals `x`. This does not assert existence of a
central-path certificate. -/
theorem isMinOn_and_eq_of_certificate {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ}
    {μ : ℝ} {x s : κ → ℝ} {y : ι → ℝ}
    (hμ : 0 < μ) (hx : x ∈ positiveFeasible A b)
    (hdual : Aᵀ *ᵥ y + s = c) (hcomp : ∀ j, x j * s j = μ) :
    IsMinOn (objective c μ) (positiveFeasible A b) x ∧
      ∀ z ∈ positiveFeasible A b, IsMinOn (objective c μ) (positiveFeasible A b) z → z = x := by
  refine ⟨isMinOn_iff.mpr ?_, ?_⟩
  · intro z hz
    by_cases hzx : z = x
    · simp [hzx]
    · exact (objective_lt_of_certificate hμ hx hz hdual hcomp hzx).le
  · intro z hz hm
    by_contra hzx
    have hlt := objective_lt_of_certificate hμ hx hz hdual hcomp hzx
    exact hlt.not_ge (isMinOn_iff.mp hm x hx)

end MathlibExt.Analysis.LPBarrier
