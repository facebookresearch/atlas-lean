/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.CochranIndependence
public import MathlibExt.Probability.Statistics.LinearModel.FittedProjection

/-!
# Saturated cell-indicator regression

For finitely many real observations assigned to finitely many cells, the least-squares fit
on all cell indicators without an intercept gives each observation its cell mean. The
coefficients of occupied cells are determined by the fit; those of empty cells can be
chosen independently. The residual at the cell-mean fit sums to zero on each cell, so it
is orthogonal to every fitted vector.

## References

* ATLAS, *A saturated cell-indicator regression reproduces cell means*, statement and proof
  paragraph, in the Ordinary least squares roadmap.
-/

public section

namespace MathlibExt.Probability.Statistics.LinearModel

open Finset ProbabilityTheory WithLp
open scoped RealInnerProductSpace

/-- **A saturated cell-indicator regression reproduces cell means.** For finite observation
and cell types (with decidable equality on the cells), `X` has entry `1` precisely when
observation `i` belongs to cell `c`, and `0` otherwise. There is no intercept column.
A coefficient vector minimizes the Euclidean residual norm if and only if each occupied
cell's coefficient is the arithmetic mean of its responses. Every minimizer gives each
observation its cell mean as the fitted value. Any prescribed values on the empty cells
can be realized simultaneously by a minimizer. Although `groupMean` is zero on empty
cells, no coefficient is constrained by that convention there.

Source: ATLAS, *A saturated cell-indicator regression reproduces cell means*, statement and
proof paragraph. -/
theorem saturated_cell_least_squares {ι C : Type*} [Fintype ι] [Fintype C] [DecidableEq C]
    (cell : ι → C) (y : EuclideanSpace ℝ ι) :
    let X : Matrix ι C ℝ := Matrix.of fun i c => if cell i = c then 1 else 0
    let A := X.toEuclideanLin
    let m := groupMean cell (fun i => y i)
    let minimizes := fun b => ∀ a, ‖y - A b‖ ≤ ‖y - A a‖
    (∀ b, minimizes b ↔ ∀ c, (∃ i, cell i = c) → b c = m c) ∧
      (∀ b, minimizes b → ∀ i, A b i = m (cell i)) ∧
      (∀ v : C → ℝ, ∃ b, minimizes b ∧ ∀ c, (∀ i, cell i ≠ c) → b c = v c) := by
  intro X A m minimizes
  have hA (b : EuclideanSpace ℝ C) (i : ι) : A b i = b (cell i) := by
    change X.toEuclideanLin b i = _
    simp [X, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, ite_mul]
  have hsum (c : C) : ∑ i with cell i = c, (y i - m (cell i)) = 0 := by
    have hc : (∑ i with cell i = c, m (cell i)) = ∑ i with cell i = c, m c :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [sum_sub_distrib, hc, sum_const, nsmul_eq_mul]
    by_cases h : ({i | cell i = c} : Finset ι).card = 0
    · simp [card_eq_zero.mp h]
    · have h' : (({i | cell i = c} : Finset ι).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
      dsimp [m, groupMean]
      rw [mul_div_cancel₀ _ h', sub_self]
  -- The residual of the cell-mean fit is orthogonal to the design range.
  have hproj : A.range.starProjection y = A (toLp 2 m) := by
    apply A.range.eq_starProjection_of_mem_of_inner_eq_zero ⟨toLp 2 m, rfl⟩
    rintro _ ⟨b, rfl⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      PiLp.sub_apply, hA]
    rw [← Finset.sum_fiberwise (g := cell) (f := fun i => b (cell i) * (y i - m (cell i)))]
    apply sum_eq_zero
    intro c _
    calc
      (∑ i with cell i = c, b (cell i) * (y i - m (cell i))) =
          ∑ i with cell i = c, b c * (y i - m (cell i)) :=
        sum_congr rfl fun i hi => congrArg (fun x => b x * (y i - m (cell i))) (mem_filter.mp hi).2
      _ = 0 := by rw [← mul_sum, hsum, mul_zero]
  have hchar : ∀ b, minimizes b ↔ A b = A (toLp 2 m) := by
    rw [← hproj]
    exact (least_squares_fitted_projection X y).1
  have hfit (b : EuclideanSpace ℝ C) (hb : minimizes b) (i : ι) : A b i = m (cell i) := by
    rw [(hchar b).mp hb, hA]
  have hcoeff (b : EuclideanSpace ℝ C) :
      minimizes b ↔ ∀ c, (∃ i, cell i = c) → b c = m c := by
    constructor
    · rintro hb c ⟨i, rfl⟩
      simpa only [hA] using hfit b hb i
    · intro hb
      apply (hchar b).mpr
      ext i
      simpa only [hA, WithLp.ofLp_toLp] using hb (cell i) ⟨i, rfl⟩
  refine ⟨hcoeff, hfit, fun v => ?_⟩
  classical
  let b : EuclideanSpace ℝ C := toLp 2 fun c => if ∃ i, cell i = c then m c else v c
  refine ⟨b, (hcoeff b).mpr (fun c hc => ?_), fun c hc => ?_⟩
  · simp [b, hc]
  · simp [b, not_exists.mpr hc]

end MathlibExt.Probability.Statistics.LinearModel
