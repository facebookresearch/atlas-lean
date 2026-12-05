/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import DomainsTest.Economics.HiddenAction

/-!
# One-import client for the two-effort project

Run `lake build DomainsTest.Economics.HiddenAction`, then
`lake env lean docs/teaching/examples/ContractTheoryCapstone.lean` from the repository root.
`false` is low effort, `true` is high effort, and `bonus b` pays zero on failure.
The numerical examples use this project and its definitions of best response and selection.
The final example instead considers any hidden-action model with finitely many outcomes. If two
actions have the same outcome law and cost, then at any wage either both are best responses or
neither is. The same equivalence holds for principal-favorable selection.
-/

open DomainsTest.Economics.HiddenAction

example (b : ℝ) : project.BestResponse (bonus b) true ↔ 2 ≤ b := high_weak_iff b
example (b : ℝ) : project.StrictlyImplements (bonus b) true ↔ 2 < b := high_strict_iff b

example : project.BestResponse (bonus 2) false ∧ project.BestResponse (bonus 2) true :=
  ⟨boundary.1, boundary.2.1⟩
example : project.agentUtility (bonus 2) false = 1 / 2 ∧
    project.agentUtility (bonus 2) true = 1 / 2 := ⟨boundary.2.2.1, boundary.2.2.2.1⟩
example : project.profit (bonus 2) false = 1 / 2 ∧ project.profit (bonus 2) true = 3 / 2 :=
  boundary.2.2.2.2
example : project.Selected (bonus 2) true ∧ ¬project.Selected (bonus 2) false := favorable_boundary
example : ¬project.StrictlyImplements (bonus 2) true := by
  rw [high_strict_iff]
  exact lt_irrefl _

example : project.StrictlyImplements (bonus (5 / 2)) true ∧
    project.profit (bonus (5 / 2)) true = 9 / 8 := ⟨strict_bonus.1, strict_bonus.2.2⟩
example : project.StrictlyImplements (bonus 0) false ∧ project.profit (bonus 0) false = 1 :=
  zero_bonus

example {w : Fin 2 → ℝ} (hw : Domains.Economics.HiddenAction.Model.LimitedLiability w) {a : Bool}
    (ha : project.BestResponse w a) : project.profit w a ≤ 3 / 2 := optimal_hidden hw ha

example : project.profit (fun _ => 1) true = 2 ∧ ¬project.BestResponse (fun _ => 1) true :=
  observable_high.2

-- Two wages and two observed responses give a revealed-preference inequality.
example : project.payment (bonus 2) false - project.payment (bonus 0) false ≤
    project.payment (bonus 2) true - project.payment (bonus 0) true :=
  project.revealed_payment_difference boundary.2.1 (project.selected_of_strict zero_bonus.1).1

-- Identical laws and costs imply simultaneous selection or rejection, not unconditional selection.
example {A O : Type*} [Fintype O] (M : Domains.Economics.HiddenAction.Model A O)
    (w : O → ℝ) {a b : A} (hl : M.law a = M.law b) (hc : M.cost a = M.cost b) :
    (M.BestResponse w a ↔ M.BestResponse w b) ∧ (M.Selected w a ↔ M.Selected w b) := by
  have hpay (v : O → ℝ) : M.payment v a = M.payment v b := by
    simp only [Domains.Economics.HiddenAction.Model.payment, hl]
  have hu : M.agentUtility w a = M.agentUtility w b := by
    rw [Domains.Economics.HiddenAction.Model.agentUtility,
      Domains.Economics.HiddenAction.Model.agentUtility, hpay, hc]
  have hp : M.profit w a = M.profit w b := by
    rw [Domains.Economics.HiddenAction.Model.profit, Domains.Economics.HiddenAction.Model.profit,
      hpay M.reward, hpay w]
  have hb : M.BestResponse w a ↔ M.BestResponse w b := by
    simp only [Domains.Economics.HiddenAction.Model.BestResponse, hu]
  exact ⟨hb, by simp only [Domains.Economics.HiddenAction.Model.Selected, hb, hp]⟩
