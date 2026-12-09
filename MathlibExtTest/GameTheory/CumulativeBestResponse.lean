/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CumulativeBestResponse

/-! # Tests for best responses to cumulative scores and empirical distributions -/

open Matrix Convexity Finset
open MathlibExt.GameTheory.CumulativeBestResponse

namespace MathlibExtTest.GameTheory.CumulativeBestResponse

/-- Exercise matrix: rows `(3, 0)` and `(1, 2)`. -/
noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := of ![![3, 0], ![1, 2]]

/-- Exercise history: the column player played `0, 1, 1`. -/
def h : Fin 3 → Fin 2 := ![0, 1, 1]

/-- The cumulative scores are `3` and `5`. -/
example : cumScore A h 0 = 3 ∧ cumScore A h 1 = 5 := by
  constructor <;> norm_num [cumScore, A, h, Fin.sum_univ_three]

/-- The empirical distribution is `(1/3, 2/3)`. -/
example : (empiricalStrategy (by norm_num) h).weights 0 = 1 / 3 ∧
    (empiricalStrategy (by norm_num) h).weights 1 = 2 / 3 := by
  rw [empiricalStrategy_weights, empiricalStrategy_weights]
  have h0 : #{t | h t = 0} = 1 := by decide
  have h1 : #{t | h t = 1} = 2 := by decide
  rw [h0, h1]
  norm_num

/-- Solution: row `1` is the cumulative-score leader and row `0` is not. -/
theorem leader_one : IsMaxOn (cumScore A h) Set.univ 1 := by
  rw [isMaxOn_univ_iff]
  intro l
  fin_cases l <;> norm_num [cumScore, A, h, Fin.sum_univ_three]

example : ¬ IsMaxOn (cumScore A h) Set.univ 0 := by
  intro hmax
  have := isMaxOn_univ_iff.1 hmax 1
  simp [cumScore, A, h, Fin.sum_univ_three] at this
  norm_num at this

/-- Solution: row `1` is therefore a best response to the empirical distribution, against every
mixed row strategy. -/
example (p : StdSimplex ℝ (Fin 2)) :
    p.weights ⬝ᵥ (A *ᵥ (empiricalStrategy (by norm_num) h).weights) ≤
      (StdSimplex.single (R := ℝ) 1).weights ⬝ᵥ
        (A *ᵥ (empiricalStrategy (by norm_num) h).weights) :=
  (isBestResponse_empirical_iff_isMaxOn_cumScore _ A h 1).2 leader_one p

/-- Ties: in the identity game against the history `0, 1` both rows lead. -/
example (i : Fin 2) :
    IsMaxOn (cumScore (of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) ![0, 1]) Set.univ i := by
  rw [isMaxOn_univ_iff]
  intro l
  fin_cases i <;> fin_cases l <;> simp [cumScore]

/-- Empty history: every row leads, so a tie-breaking convention is needed. -/
example (i : Fin 2) (h0 : Fin 0 → Fin 2) : IsMaxOn (cumScore A h0) Set.univ i :=
  isMaxOn_cumScore_zero A h0 i

/-- Empty history: dividing counts by `T = 0` does not give a distribution (its weights sum to
`0`, not `1`), which is why `empiricalStrategy` requires `0 < T`. -/
example (h0 : Fin 0 → Fin 2) : ∑ j : Fin 2, ((#{t | h0 t = j} : ℝ) / (0 : ℕ)) ≠ 1 := by
  simp

/-- Positive rescaling and shifting does not change the leader. -/
example : IsMaxOn (fun l => 7 * cumScore A h l - 4) Set.univ 1 := by
  have := (isMaxOn_univ_smul_add_iff (cumScore A h) 1 (by norm_num : (0 : ℝ) < 7) (-4)).2 leader_one
  simpa [sub_eq_add_neg] using this

/-- A negative rescaling reverses the leader: the hypothesis `0 < c` is needed. -/
example : ¬ IsMaxOn (fun l => -1 * cumScore A h l + 0) Set.univ 1 := by
  intro hmax
  have := isMaxOn_univ_iff.1 hmax 0
  simp [cumScore, A, h, Fin.sum_univ_three] at this
  norm_num at this

/-- General finite games: the fixed deviation with the largest regret is the one with the
smallest counterfactual cumulative cost, i.e. the best response to the empirical joint law. -/
example (cost : Fin 2 → (Fin 2 → Fin 2) → ℝ) (play : Fin 3 → Fin 2 → Fin 2) (a b : Fin 2) :
    MathlibExt.GameTheory.NoRegretDynamics.regret cost play 0 b ≤
        MathlibExt.GameTheory.NoRegretDynamics.regret cost play 0 a ↔
      ∑ s, MathlibExt.GameTheory.NoRegretDynamics.empirical play s *
          cost 0 (Function.update s 0 a) ≤
        ∑ s, MathlibExt.GameTheory.NoRegretDynamics.empirical play s *
          cost 0 (Function.update s 0 b) :=
  (regret_le_regret_iff cost play 0 a b).trans
    (counterfactualCost_le_iff_empirical cost play 0 a b)

end MathlibExtTest.GameTheory.CumulativeBestResponse
