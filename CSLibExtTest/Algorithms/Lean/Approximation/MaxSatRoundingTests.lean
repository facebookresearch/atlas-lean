/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxSatRounding

@[expose] public section

open Cslib.Logic.LegacyPL CSLibExt.Algorithms.Approximation.MaxSat

namespace CSLibExtTest.Algorithms.Lean.Approximation.MaxSatRounding

/-- Johnson's assignment satisfies the two-literal clause `x₀ ∨ ¬x₁` with probability `3/4`. -/
example : clauseSatProb (fun _ => 1 / 2) half_mem_Icc [(0, true), (1, false)] (by decide) =
    3 / 4 := by
  rw [clauseSatProb_half]; norm_num

/-- The rounding factors `β₁ = 1` and `β₂ = 3/4`. -/
example : roundingFactor 1 = 1 ∧ roundingFactor 2 = 3 / 4 := by
  constructor <;> norm_num [roundingFactor]

/-- `β₃ = 1 - (2/3)³ = 19/27`. -/
example : roundingFactor 3 = 19 / 27 := by norm_num [roundingFactor]

/-- For clauses of one and two literals, Johnson's `1 - 2⁻ᵏ` and `β_k` add up to exactly `3/2`. -/
example : (1 - (1 / 2 : ℝ) ^ 1) + roundingFactor 1 = 3 / 2 ∧
    (1 - (1 / 2 : ℝ) ^ 2) + roundingFactor 2 = 3 / 2 := by
  constructor <;> norm_num [roundingFactor]

/-- The instance `x₀`, `¬x₀` (weights 1): each clause has distinct variables, and `y₀ = 1/2`,
`z = (1/2, 1/2)` is feasible for (LP). -/
def clauses : Fin 2 → CNFClause := ![[(0, true)], [(0, false)]]

theorem clauses_nodup : ∀ j, ((clauses j).map Prod.fst).Nodup := by decide

example : LPFeasible clauses (fun _ => 1 / 2) ![1 / 2, 1 / 2] := by
  refine ⟨fun _ => by norm_num, fun j => ?_⟩
  fin_cases j <;> norm_num [clauses, lpClauseBound, literalProb]

/-- Non-vacuity of Theorem 4.1 on that instance. -/
example : (3 / 4 : ℝ) * ∑ j, (fun _ => (1 : ℝ)) j * (![1 / 2, 1 / 2] : Fin 2 → ℝ) j ≤
    max (expectedWeight (fun _ => 1) clauses clauses_nodup (fun _ => 1 / 2) half_mem_Icc)
      (expectedWeight (fun _ => 1) clauses clauses_nodup (fun _ => 1 / 2) half_mem_Icc) := by
  have hf : LPFeasible clauses (fun _ => 1 / 2) ![1 / 2, 1 / 2] := by
    refine ⟨fun _ => by norm_num, fun j => ?_⟩
    fin_cases j <;> norm_num [clauses, lpClauseBound, literalProb]
  obtain ⟨h1, h2⟩ := three_quarters_le_max_expectedWeight clauses_nodup (fun _ => zero_le_one) hf
  linarith

/-- Distinct variables: for `x₀ ∨ ¬x₁` the closed form is `1 - (1 - p₀) p₁`. -/
example (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    clauseSatProb p hp [(0, true), (1, false)] (by decide) = 1 - (1 - p 0) * p 1 := by
  simp [clauseSatProb, literalProb]

open Classical in
/-- The closed form is the satisfaction probability: the assignments of `x₀` and `x₁` that satisfy
`x₀ ∨ ¬x₁`, weighted by independent rounding, have total probability `1 - (1 - p₀) p₁`. -/
example (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∑ a : ([(0, true), (1, false)].map Prod.fst).toFinset → Bool,
      (∏ i, if a i then p i else 1 - p i) *
        (if CNFClause.Satisfies (fun n => if h : n ∈ ([(0, true), (1, false)].map Prod.fst).toFinset
            then a ⟨n, h⟩ else false) [(0, true), (1, false)] then 1 else 0) =
      1 - (1 - p 0) * p 1 := by
  rw [← clauseSatProb_eq_sum_assignments p hp (by decide)]
  simp [clauseSatProb, literalProb]

/-- Clauses that repeat a variable are excluded by the hypothesis of distinct variables, in the
same polarity (`x₀ ∨ x₀`, whose closed form at `p₀ = 1/2` would be `3/4` while the clause is
satisfied with probability `1/2`) or in opposite polarities (`x₀ ∨ ¬x₀`). -/
example : ¬ ([(0, true), (0, true)].map Prod.fst).Nodup ∧
    ¬ ([(0, true), (0, false)].map Prod.fst).Nodup := by
  decide

/-- The single clause `x₀ ∨ x₁ ∨ x₂`. -/
private def clause3 : Fin 1 → CNFClause := fun _ => [(0, true), (1, true), (2, true)]

private theorem clause3_nodup : ∀ j, ((clause3 j).map Prod.fst).Nodup := fun _ => by
  unfold clause3; decide

private theorem third_mem : ∀ _ : ℕ, 0 ≤ (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) ≤ 1 := fun _ => by norm_num

private theorem clause3_feasible : LPFeasible clause3 (fun _ => 1 / 3) (fun _ => 1) :=
  ⟨third_mem, fun _ => ⟨by norm_num, le_rfl,
    by norm_num [lpClauseBound, literalProb, clause3]⟩⟩

/-- `y = 1/3`, `z = 1` is optimal for (LP) of `x₀ ∨ x₁ ∨ x₂`, yet rounding with it satisfies the
clause with probability `19/27 < 3/4`, missing it with probability `8/27`; fair rounding gives
`7/8`. Rounding alone at an LP optimum does not give `3/4`. -/
example : (∀ y' z', LPFeasible clause3 y' z' →
      ∑ j, (fun _ => (1 : ℝ)) j * z' j ≤ ∑ j : Fin 1, (fun _ => (1 : ℝ)) j * (fun _ => (1 : ℝ)) j) ∧
    clauseSatProb (fun _ => 1 / 3) third_mem [(0, true), (1, true), (2, true)] (by decide) =
      19 / 27 ∧
    (19 / 27 : ℝ) < 3 / 4 ∧
    1 - clauseSatProb (fun _ => 1 / 3) third_mem [(0, true), (1, true), (2, true)] (by decide) =
      8 / 27 ∧
    clauseSatProb (fun _ => 1 / 2) half_mem_Icc [(0, true), (1, true), (2, true)] (by decide) =
      7 / 8 := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · rintro y' z' ⟨-, hz⟩
    simpa using (hz 0).2.1
  · norm_num [clauseSatProb, literalProb]
  · norm_num [clauseSatProb, literalProb]
  · rw [clauseSatProb_half _ (by decide)]
    norm_num

/-- The better of the two roundings meets `3/4` at that LP optimum, for every assignment, through
the optimal-LP form of Theorem 4.1. -/
example (a : ℕ → Bool) :
    (3 / 4 : ℝ) * satisfiedWeight (fun _ => 1) clause3 a ≤
      max (expectedWeight (fun _ => 1) clause3 clause3_nodup (fun _ => 1 / 2) half_mem_Icc)
        (expectedWeight (fun _ => 1) clause3 clause3_nodup (fun _ => 1 / 3) third_mem) :=
  three_quarters_le_max_expectedWeight_of_optimal clause3_nodup (fun _ => by norm_num)
    clause3_feasible (fun y' z' h => by obtain ⟨-, hz⟩ := h; simpa using (hz 0).2.1) a

/-! The rounding probabilities must lie in `[0, 1]`: with `p₀ = 2`, for which the clause `x₀`
would be satisfied with "probability" `2`, the proof of `p₀ ≤ 1` cannot be given. -/

/--
error: unsolved goals
x✝ : ℕ
⊢ False
-/
#guard_msgs in
noncomputable example : ℝ := clauseSatProb (fun _ => 2) (fun _ => by norm_num) [(0, true)] (by decide)

end CSLibExtTest.Algorithms.Lean.Approximation.MaxSatRounding
