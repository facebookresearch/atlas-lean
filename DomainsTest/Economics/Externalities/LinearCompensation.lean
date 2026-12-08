/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.LinearCompensation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The liabilities of linear compensation always sum to the target total contribution, and when
every player applies linear compensation the contributions stay at the targets. On a game with
three players, one period in which player `0` contributes nothing raises its liability and lowers
the others'. With at least one player, the cost-sensitivity conditions, required for all real
contributions, force the cost sensitivity to vanish everywhere and every cost to be at most `0`
(see #27764). -/

open MathlibExt.GameTheory.DiscountedRepeatedGame Domains.Economics.LinearCompensation

namespace LinearCompensationTest

variable {ι : Type*} [Fintype ι]

-- After every history, the liabilities sum to the target total contribution.
example (P : RepeatedPublicGoodGame ι) (α : ℝ) (h : History (fun _ : ι => ℝ)) :
    ∑ i, P.liability α h i = P.QStar :=
  P.sum_liability α h

-- When every player applies linear compensation, every player contributes its target in every
-- period of the play from the start.
example (P : RepeatedPublicGoodGame ι) {α : ℝ} {σ : Policy (fun _ : ι => ℝ)}
    (hσ : ∀ i, P.IsLinC α σ i) (t : ℕ) : σ (historyAt σ [] t) = P.qStar :=
  P.play_eq_qStar_of_isLinC hσ t

-- With a player, the cost sensitivity vanishes at every positive total contribution: lowering
-- the contribution and the total by `x ≥ Q` gives `c i q Q ≤ x * γ Q`, which rules out `γ Q < 0`
-- and bounds the costs by `Q * γ Q`, while raising the contribution by `y` raises the cost by at
-- least `y * γ Q`, which rules out `γ Q > 0`.
private theorem gamma_eq_zero_of_pos (P : RepeatedPublicGoodGame ι) (i : ι) {Q : ℝ}
    (hQ : 0 < Q) : P.γ Q = 0 := by
  have hle : ∀ q x, Q ≤ x → P.c i q Q ≤ x * P.γ Q := fun q x hx => by
    have h1 := P.cost_sub_cost_sub_le i q Q x (by linarith)
    rw [P.cost_eq_zero_of_nonpos i (q - x) (Q - x) (by linarith), sub_zero] at h1
    exact h1
  rcases lt_trichotomy (P.γ Q) 0 with hneg | hzero | hpos
  · have hx := hle 0 (Q + (|P.c i 0 Q| + 1) / (-P.γ Q)) (by
      have : 0 ≤ (|P.c i 0 Q| + 1) / (-P.γ Q) := div_nonneg (by positivity) (by linarith)
      linarith)
    have hval : (Q + (|P.c i 0 Q| + 1) / (-P.γ Q)) * P.γ Q = Q * P.γ Q - (|P.c i 0 Q| + 1) := by
      rw [add_mul, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hneg.ne]
      ring
    rw [hval] at hx
    have := mul_neg_of_pos_of_neg hQ hneg
    have := neg_abs_le (P.c i 0 Q)
    linarith
  · exact hzero
  · have hgrow := P.le_cost_add_sub_cost i 0 Q ((Q * P.γ Q - P.c i 0 Q + 1) / P.γ Q + 1) (by
      have : 0 ≤ Q * P.γ Q - P.c i 0 Q := by linarith [hle 0 Q le_rfl]
      positivity)
    have hb := hle (0 + ((Q * P.γ Q - P.c i 0 Q + 1) / P.γ Q + 1)) Q le_rfl
    have hval : ((Q * P.γ Q - P.c i 0 Q + 1) / P.γ Q + 1) * P.γ Q =
        Q * P.γ Q - P.c i 0 Q + 1 + P.γ Q := by
      field_simp
    rw [hval] at hgrow
    linarith

-- With a player, the cost sensitivity vanishes at every total contribution `Q ≤ 0`: both cost
-- terms of the two inequalities vanish there.
private theorem gamma_eq_zero_of_nonpos (P : RepeatedPublicGoodGame ι) (i : ι) {Q : ℝ}
    (hQ : Q ≤ 0) : P.γ Q = 0 := by
  have h1 := P.cost_sub_cost_sub_le i 0 Q 1 one_pos
  have h2 := P.le_cost_add_sub_cost i 0 Q 1 one_pos
  rw [P.cost_eq_zero_of_nonpos i 0 Q hQ, P.cost_eq_zero_of_nonpos i (0 - 1) (Q - 1) (by linarith)]
    at h1
  rw [P.cost_eq_zero_of_nonpos i 0 Q hQ, P.cost_eq_zero_of_nonpos i (0 + 1) Q hQ] at h2
  linarith

-- With a player, every cost is at most `0`.
private theorem cost_nonpos (P : RepeatedPublicGoodGame ι) (i j : ι) (q Q : ℝ) :
    P.c j q Q ≤ 0 := by
  rcases le_or_gt Q 0 with hQ | hQ
  · rw [P.cost_eq_zero_of_nonpos j q Q hQ]
  · have h1 := P.cost_sub_cost_sub_le j q Q Q hQ
    rw [P.cost_eq_zero_of_nonpos j (q - Q) (Q - Q) (by linarith), sub_zero,
      gamma_eq_zero_of_pos P i hQ, mul_zero] at h1
    exact h1

-- In particular, `γ⋆ = 0` for every game with a player.
example (P : RepeatedPublicGoodGame ι) (i : ι) : P.costSensitivityAtTarget = 0 := by
  rcases le_or_gt P.QStar 0 with hQ | hQ
  · exact gamma_eq_zero_of_nonpos P i hQ
  · exact gamma_eq_zero_of_pos P i hQ

/-- Three players with benefits `f i Q = Q`, total costs `g Q = exp Q - 1`, costs and cost
sensitivity `0`, discount factor `1 / 2` and targets `1`. -/
private noncomputable def game : RepeatedPublicGoodGame (Fin 3) where
  f _ := id
  g Q := Real.exp Q - 1
  c _ _ _ := 0
  γ _ := 0
  δ := 1 / 2
  qStar _ := 1
  QStar := 3
  differentiable_f _ := differentiable_id
  differentiable_deriv_f _ := by
    rw [deriv_id']
    exact differentiable_const 1
  differentiable_g := Real.differentiable_exp.sub_const 1
  differentiable_deriv_g := by
    have h : deriv (fun Q => Real.exp Q - 1) = Real.exp := funext fun Q => by
      rw [deriv_sub_const, Real.deriv_exp]
    rw [h]
    exact Real.differentiable_exp
  f_zero _ := rfl
  g_zero := by simp
  deriv_f_pos _ Q := by simp
  deriv_deriv_f_nonpos _ Q := by simp
  deriv_g_pos Q := by
    rw [deriv_sub_const, Real.deriv_exp]
    exact Real.exp_pos Q
  deriv_deriv_g_pos Q := by
    have h : deriv (fun Q => Real.exp Q - 1) = Real.exp := funext fun Q => by
      rw [deriv_sub_const, Real.deriv_exp]
    rw [h, Real.deriv_exp]
    exact Real.exp_pos Q
  cost_sub_cost_sub_le _ _ _ _ _ := by simp
  le_cost_add_sub_cost _ _ _ _ _ := by simp
  cost_eq_zero_of_nonpos _ _ _ _ := rfl
  δ_pos := by norm_num
  δ_lt_one := by norm_num
  sum_qStar := by norm_num

-- With compensation factor `2`, after a period in which player `0` contributes `0` and the others
-- their targets, the shortfalls are `1, 0, 0`, the mean shortfall is `1 / 3`, and the liabilities
-- become `1 + 2 * (1 - 1 / 3) = 7 / 3` for player `0` and `1 + 2 * (0 - 1 / 3) = 1 / 3` for the
-- others. They still sum to `3`.
example : game.liability 2 [![0, 1, 1]] = ![7 / 3, 1 / 3, 1 / 3] := by
  funext i
  fin_cases i <;>
    norm_num [RepeatedPublicGoodGame.liability, shortfall, meanShortfall, Fin.sum_univ_three, game]

end LinearCompensationTest
