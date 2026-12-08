/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.AdditiveContracts
public import Domains.Economics.BinaryContracts
import Mathlib.Tactic.FinCases

/-!
# Optimal unrestricted contracts for additive actions

For rational singleton probabilities and positive rational item costs, the finite search of the
additive model returns a rational commission and a bundle. Its guarantee holds against *every*
real, limited-liability wage schedule on the two outcomes, even schedules paying upon failure.
The argument combines the additive threshold theorem with binary linear-contract dominance;
it does not enumerate the exponentially many possible bundles.

Source: Dütting, Ezra, Feldman and Kesselheim, *Combinatorial Contracts*, §2, Observation 2.1;
§3, the additive example following Observation 3.5.
-/

@[expose] public section

namespace Domains.Economics.AdditiveContracts.Model

open Domains.Economics.BinaryContracts

/-- **Optimal unrestricted contracts for additive actions, as a statement.**
In the rational additive model with nonnegative item weights summing to at most one and
positive item costs, the computed commission pays zero on failure and the share on success.
Its threshold bundle is a principal-favorable best response. In the real model with exactly two
observable outcomes, this pair earns the principal at least as much as any nonnegative wage
schedule at any of its weak best responses; equality is possible. -/
theorem optimalShare_unrestricted {n : ℕ} (Q : AdditiveContracts.Model n ℚ) :
    let H := (Q.ratCast ℝ).toHiddenAction
    let pay := fun o : Fin 2 => if o = 1 then (Q.optimalShare : ℝ) else 0
    H.Selected pay (Q.thresholdReply Q.optimalShare) ∧
      ∀ w, HiddenAction.Model.LimitedLiability w → ∀ S, H.BestResponse w S →
        H.profit w S ≤ H.profit pay (Q.thresholdReply Q.optimalShare) := by
  dsimp only
  let N := Q.ratCast ℝ
  refine ⟨Q.ratCast_optimalShare_hiddenAction.2.1, ?_⟩
  intro w hw S hS
  obtain ⟨α, hα, T, hT, hg⟩ := exists_linear_dominating N.toHiddenAction
    N.toHiddenAction_reward_zero (by rw [N.toHiddenAction_reward_one]; exact zero_le_one) hw hS
  have heq : linearWage N.toHiddenAction α = (fun o : Fin 2 => if o = 1 then α else 0) := by
    funext o
    fin_cases o <;> simp [linearWage, N.toHiddenAction_reward_zero, N.toHiddenAction_reward_one]
  rw [heq] at hT hg
  exact hg.trans (Q.ratCast_optimalShare_hiddenAction.2.2 α hα.1 hα.2 T hT.1)

end Domains.Economics.AdditiveContracts.Model
