/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.DirichletMultinomial
import Mathlib.Tactic

/-!
# Tests for the Dirichlet–multinomial distribution and the Pólya urn

With the parameters `(1, 1)` and two draws, the three count vectors `(2, 0)`, `(1, 1)` and
`(0, 2)` have mass `1 / 3` each: a Pólya urn with one ball of each of two colours draws the same
colour twice with probability `2 / 3`. The first coordinate then has mean `1` and variance
`2 / 3`.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.Distributions.DirichletMultinomial

/-- Three words of length three over two letters contain the first letter once. -/
example : #{s : Fin 3 → Fin 2 | (fun i ↦ #{m | s m = i}) = ![1, 2]} = 3 := by
  rw [card_filter_counts_eq]
  decide

/-- No word of length three has counts summing to two. -/
example : #{s : Fin 3 → Fin 2 | (fun i ↦ #{m | s m = i}) = ![1, 1]} = 0 := by
  rw [card_filter_counts_eq]
  decide

private theorem ones_pos : ∀ i, 0 < ![(1 : ℝ), 1] i := by
  intro i
  fin_cases i <;> simp

private theorem sum_ones : ∑ j, ![(1 : ℝ), 1] j = 2 := by
  simp [Fin.sum_univ_succ]
  norm_num

/-- The mass of the count vector `(1, 1)` is `2 · (1 · 1) / (2 · 3) = 1 / 3`. -/
theorem dirichletMultinomialReal_one_one :
    dirichletMultinomialReal 2 ![(1 : ℝ), 1] ![1, 1] = 1 / 3 := by
  rw [dirichletMultinomialReal, ite_eq_left (by decide),
    dirichletMarginal_eq_prod_ascPochhammer ones_pos]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hm : Nat.multinomial univ ![1, 1] = 2 := by decide
  rw [hm]
  norm_num [ascPochhammer_succ_eval]

/-- The mean of the first count is `2 · 1 / 2 = 1`. -/
example :
    ∑ x ∈ piAntidiag (univ : Finset (Fin 2)) (2 : ℕ),
      ((x 0 : ℕ) : ℝ) * dirichletMultinomialReal 2 ![(1 : ℝ), 1] x = 1 := by
  rw [sum_mul_dirichletMultinomialReal ones_pos, sum_ones]
  norm_num

/-- The variance of the first count is `2 · (1/2) · (1/2) · (2 + 2) / (1 + 2) = 2 / 3`. -/
example :
    ∑ x ∈ piAntidiag (univ : Finset (Fin 2)) (2 : ℕ), (((x 0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) *
        (![(1 : ℝ), 1] 0 / ∑ j, ![(1 : ℝ), 1] j)) ^ 2 *
      dirichletMultinomialReal 2 ![(1 : ℝ), 1] x = 2 / 3 := by
  rw [sum_sq_sub_dirichletMultinomialReal ones_pos, sum_ones]
  norm_num

/-- The base measure giving each of two colours probability `1 / 2`. -/
private noncomputable def halfHalf : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

private theorem halfHalf_singleton (i : Fin 2) : halfHalf {i} = 2⁻¹ := by
  fin_cases i <;> simp [halfHalf, Measure.dirac_apply']

private theorem isProbabilityMeasure_halfHalf : IsProbabilityMeasure halfHalf :=
  ⟨by simp [halfHalf, ENNReal.inv_two_add_inv_two]⟩

private theorem halfHalf_pos (i : Fin 2) : 0 < halfHalf {i} := by
  rw [halfHalf_singleton]
  norm_num

/-- The Pólya urn with one ball of each of two colours: after two draws, each colour has been
drawn once with probability `1 / 3`. -/
example : (blackwellMacQueen 2 halfHalf 2).map (fun s i ↦ #{j | s j = i}) {![1, 1]} =
    ENNReal.ofReal (1 / 3) := by
  have := isProbabilityMeasure_halfHalf
  rw [map_counts_blackwellMacQueen (by norm_num) halfHalf_pos]
  have hp : (fun i : Fin 2 ↦ (2 : ℝ) * halfHalf.real {i}) = ![(1 : ℝ), 1] := by
    funext i
    rw [measureReal_def, halfHalf_singleton]
    fin_cases i <;> norm_num
  rw [hp, dirichletMultinomialReal_one_one]

/-- In the same urn, the expected number of draws of the first colour among two is `1`. -/
example : ∫ s, (#{j | s j = 0} : ℝ) ∂blackwellMacQueen 2 halfHalf 2 = 1 := by
  have := isProbabilityMeasure_halfHalf
  rw [integral_counts_blackwellMacQueen (by norm_num) halfHalf_pos, measureReal_def,
    halfHalf_singleton]
  norm_num

end MathlibExtTest.Probability.Distributions.DirichletMultinomial
