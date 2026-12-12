/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-! # Linear Markov branching models of cell fate -/

open Finset Matrix MeasureTheory Set

@[expose] public section

namespace Domains.Biology.Demography.HomeostaticCloneSize

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rates for independent single-cell division, state transitions, and loss. The
probabilities for a division are given on ordered daughter pairs; either ordering can be
used to represent an asymmetric division.

Source: Parigini and Greulich, [eLife 9:e56532, equations (3)–(5)](https://doi.org/10.7554/eLife.56532). -/
structure Rates (ι : Type*) where
  /-- Division rate per cell of each type. -/
  divide : ι → ℝ
  /-- Conditional law of the two daughter types. -/
  offspring : ι → ι → ι → ℝ
  /-- Transition rate from the first type to the second. -/
  move : ι → ι → ℝ
  /-- Removal rate per cell. -/
  loss : ι → ℝ

variable (M : Rates ι)

/-- Nonnegative rates and normalized nonnegative probabilities for daughter pairs.

Source: Parigini and Greulich, [eLife 9:e56532, equations (3)–(5)](https://doi.org/10.7554/eLife.56532). -/
structure Admissible : Prop where
  /-- Division rates are nonnegative. -/
  divide_nonneg : ∀ i, 0 ≤ M.divide i
  /-- Direct transition rates are nonnegative. -/
  move_nonneg : ∀ i j, 0 ≤ M.move i j
  /-- Removal rates are nonnegative. -/
  loss_nonneg : ∀ i, 0 ≤ M.loss i
  /-- Each ordered pair has nonnegative probability. -/
  offspring_nonneg : ∀ i j k, 0 ≤ M.offspring i j k
  /-- The offspring probabilities sum to one for each mother type. -/
  offspring_sum : ∀ i, ∑ j, ∑ k, M.offspring i j k = 1

/-- Probability that a randomly chosen daughter of a type `i` mother has type `j`.

Source: Parigini and Greulich, [eLife 9:e56532, after equation (6)](https://doi.org/10.7554/eLife.56532). -/
noncomputable def daughter (i j : ι) : ℝ :=
  (∑ k, (M.offspring i j k + M.offspring i k j)) / 2

/-- Total production rate of type `j` due to one cell of type `i`, before subtracting
consumption of the mother.

Source: Parigini and Greulich, [eLife 9:e56532, after equation (8)](https://doi.org/10.7554/eLife.56532). -/
noncomputable def production (i j : ι) : ℝ := 2 * M.divide i * daughter M i j + M.move i j

/-- The diagonal removal term due to division, state changes, and loss.

Source: Parigini and Greulich, [eLife 9:e56532, after equation (8)](https://doi.org/10.7554/eLife.56532). -/
noncomputable def removal (i : ι) : ℝ := M.divide i + (∑ j, M.move i j) + M.loss i

/-- Mean evolution matrix for column vectors. Column `j` is the mother type and row `i`
is the receiving type, with `removal` subtracted on the diagonal.

Source: Parigini and Greulich, [eLife 9:e56532, equations (6)–(8)](https://doi.org/10.7554/eLife.56532). -/
noncomputable def meanMatrix : Matrix ι ι ℝ :=
  Matrix.of (fun i j => production M j i) - Matrix.diagonal (removal M)

omit [DecidableEq ι] in
/-- The distribution of a randomly chosen daughter is normalized.

Source: Parigini and Greulich, [eLife 9:e56532, after equation (6)](https://doi.org/10.7554/eLife.56532).

Normalization is derived here by summing each of the two marginals. -/
theorem sum_daughter (h : Admissible M) (i : ι) : ∑ j, daughter M i j = 1 := by
  unfold daughter
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib]
  have he : (∑ j, ∑ k, M.offspring i k j) = 1 := (Finset.sum_comm).trans (h.offspring_sum i)
  rw [h.offspring_sum i, he]
  norm_num

/-- The mean evolution matrix is Metzler: its off-diagonal entries are nonnegative.

Source: Parigini and Greulich, [eLife 9:e56532, discussion of equation (8)](https://doi.org/10.7554/eLife.56532). -/
theorem meanMatrix_metzler (h : Admissible M) (i j : ι) (hne : i ≠ j) :
    0 ≤ meanMatrix M i j := by
  have hd : 0 ≤ daughter M j i := div_nonneg
    (Finset.sum_nonneg fun k _ => add_nonneg (h.offspring_nonneg j i k)
      (h.offspring_nonneg j k i)) (by norm_num)
  simpa [meanMatrix, production, Matrix.diagonal_apply_ne _ hne] using
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (h.divide_nonneg j)) hd) (h.move_nonneg j i)

/-- The total-population drift in a mother column is division rate minus loss rate.

Source: Parigini and Greulich, [eLife 9:e56532, equations (6)–(8)](https://doi.org/10.7554/eLife.56532).

The column-sum identity is derived here by cancelling state-change terms and using the
fact that division replaces one mother with two daughters. -/
theorem sum_meanMatrix_column (h : Admissible M) (j : ι) :
    ∑ i, meanMatrix M i j = M.divide j - M.loss j := by
  simp only [meanMatrix, Matrix.sub_apply, Matrix.of_apply, Finset.sum_sub_distrib, production,
    Matrix.diagonal_apply, Finset.sum_ite_eq', Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_daughter M h, mul_one, removal]
  rw [ite_eq_left (Finset.mem_univ j)]
  ring

/-- Backward probability-generating-function vector field for the descendants of one
initial cell of each type. The division term multiplies the two daughters' generating
functions, the transition term replaces the type, and loss produces the empty clone.

Source: Parigini and Greulich, [eLife 9:e56532, equations (3)–(5) and Appendix 1, stochastic process modelling](https://doi.org/10.7554/eLife.56532).

The backward generating-function equation is derived here from the first event. -/
noncomputable def pgfField (z : ι → ℝ) (i : ι) : ℝ :=
  M.divide i * ((∑ j, ∑ k, M.offspring i j k * (z j * z k)) - z i) +
    (∑ j, M.move i j * (z j - z i)) + M.loss i * (1 - z i)

omit [DecidableEq ι] in
/-- The vector of generating-function values at one is fixed, as required for probability
normalization.

Source: Parigini and Greulich, [eLife 9:e56532, equations (3)–(5)](https://doi.org/10.7554/eLife.56532).

This check on the generating-function field is derived here. -/
theorem pgfField_one (h : Admissible M) (i : ι) : pgfField M (fun _ => 1) i = 0 := by
  simp [pgfField, h.offspring_sum i]

/-- Joint probability generating function of all type counts at a time.

Source: Parigini and Greulich, [eLife 9:e56532, equations (3)–(5) and Appendix 1, stochastic process modelling](https://doi.org/10.7554/eLife.56532).

The joint monomial uses the same `z^count` convention as the one-count PGF. -/
noncomputable def jointPGF (law : Measure (ι → ℕ)) (z : ι → ℝ) : ℝ :=
  ∫ x, ∏ j, z j ^ x j ∂law

/-- The time marginals of the Markov branching experiment, started from one cell of each
possible type. This specifies their backward PGF equations on `[0,1]`, with unit mass at
the corresponding single-cell state at time zero.

Source: Parigini and Greulich, [eLife 9:e56532, equations (3)–(5) and Appendix 1, stochastic process modelling](https://doi.org/10.7554/eLife.56532).

The marginal formulation is derived here by conditioning on the first event. -/
structure IsBranchingLaw (law : ι → ℝ → Measure (ι → ℕ)) : Prop where
  /-- Every nonnegative-time marginal is a probability measure. -/
  probability : ∀ i t, 0 ≤ t → IsProbabilityMeasure (law i t)
  /-- Initial state is exactly one cell of the indicated type. -/
  initial : ∀ i, law i 0 = Measure.dirac (Pi.single i 1)
  /-- The generating functions of the time marginals satisfy the branching equations. -/
  ode : ∀ (z : ι → ℝ), (∀ i, z i ∈ Set.Icc 0 1) → ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun u => jointPGF (law i u) z)
      (pgfField M (fun j => jointPGF (law j t) z) i) (Ici 0) t

/-- Every positive-rate division in the renewing compartment preserves exactly one renewing
cell (invariant asymmetry).

Source: Parigini and Greulich, [eLife 9:e56532, discussion after equation (9)](https://doi.org/10.7554/eLife.56532). -/
def IsGIA (R : Set ι) : Prop :=
  ∀ i ∈ R, ∀ j k, 0 < M.divide i * M.offspring i j k →
    (j ∈ R ∧ k ∉ R) ∨ (k ∈ R ∧ j ∉ R)

/-- At least one positive-rate renewing division has two or zero renewing daughters
(population asymmetry). The classification concerns divisions, not a non-Markovian
approximation of the whole network.

Source: Parigini and Greulich, [eLife 9:e56532, discussion after equation (9)](https://doi.org/10.7554/eLife.56532). -/
def IsGPA (R : Set ι) : Prop :=
  ∃ i ∈ R, ∃ j k, 0 < M.divide i * M.offspring i j k ∧
    ((j ∈ R ∧ k ∈ R) ∨ (j ∉ R ∧ k ∉ R))

omit [Fintype ι] [DecidableEq ι] in
/-- Either every actual renewing division is asymmetric, or some actual renewing division
is symmetric, but not both.

Source: Parigini and Greulich, [eLife 9:e56532, discussion after equation (9)](https://doi.org/10.7554/eLife.56532).

The predicate equivalence is derived here by considering membership of each daughter. -/
theorem not_gia_iff_gpa (R : Set ι) : ¬ IsGIA M R ↔ IsGPA M R := by
  classical
  constructor
  · intro hn
    by_contra h
    apply hn
    intro i hi j k hp
    by_cases hj : j ∈ R <;> by_cases hk : k ∈ R
    · exact (h ⟨i, hi, j, k, hp, Or.inl ⟨hj, hk⟩⟩).elim
    · exact Or.inl ⟨hj, hk⟩
    · exact Or.inr ⟨hk, hj⟩
    · exact (h ⟨i, hi, j, k, hp, Or.inr ⟨hj, hk⟩⟩).elim
  · rintro ⟨i, hi, j, k, hp, h | h⟩ hg <;> rcases hg i hi j k hp with hh | hh
    · exact hh.2 h.2
    · exact hh.2 h.1
    · exact h.1 hh.1
    · exact h.2 hh.1

end Domains.Biology.Demography.HomeostaticCloneSize
