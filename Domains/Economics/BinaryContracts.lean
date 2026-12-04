/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.HiddenAction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear contracts with binary outcomes

Suppose there are finitely many actions and exactly two observable outcomes. Failure (outcome `0`)
has reward zero, and success (outcome `1`) has nonnegative reward. Given a nonnegative wage and
any weak best response to it, some share in `[0, 1]` earns at least as much for the principal at
a favorable best response.
If the action set is nonempty, one share attains the optimum over all nonnegative wages.
Three outcomes can separate the two classes:
observably different signals with the same reward can be paid differently by a wage
schedule but not by a share of reward.

Sources: Dütting, Ezra, Feldman and Kesselheim, *Combinatorial Contracts*, Observation 2.1
and Appendix A (arXiv:2109.14260); Dütting, Feldman and Talgam-Cohen, *Algorithmic Contract
Theory: A Survey*, Proposition 3.9 (arXiv:2412.16384).
-/

@[expose] public section

namespace Domains.Economics.BinaryContracts

open HiddenAction Convexity MathlibExt.Economics.ExpectedUtility

/-- The wage that pays the same share of gross reward in every observable outcome. -/
noncomputable def linearWage {A O : Type*} (M : Model A O) (α : ℝ) (o : O) : ℝ :=
  α * M.reward o

/-- A nonnegative share of nonnegative rewards satisfies limited liability. -/
theorem limitedLiability_linearWage {A O : Type*} (M : Model A O) {α : ℝ}
    (hα : 0 ≤ α) (hr : ∀ o, 0 ≤ M.reward o) : Model.LimitedLiability (linearWage M α) :=
  fun o => mul_nonneg hα (hr o)

/-- Expected wages under a linear contract are the same share of expected gross reward. -/
theorem payment_linearWage {A O : Type*} [Fintype O] (M : Model A O) (α : ℝ) (a : A) :
    M.payment (linearWage M α) a = α * M.payment M.reward a := by
  simp only [Model.payment, expectedUtility, linearWage, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- With exactly two observable outcomes, outcome `0` denoting failure and `1` success, the
expected wage at action `a` equals `w 0 + p * (w 1 - w 0)`, where `p` is its success probability. -/
theorem payment_fin_two {A : Type*} (M : Model A (Fin 2)) (w : Fin 2 → ℝ) (a : A) :
    M.payment w a = w 0 + (M.law a).weights 1 * (w 1 - w 0) := by
  rw [Model.payment, expectedUtility, Fin.sum_univ_two]
  have h := (M.law a).total_fin_two
  nlinarith only [congrArg (fun x : ℝ => w 0 * x) h]

/-- Suppose there are finitely many actions and exactly two observable outcomes: failure (`0`)
with reward zero and success (`1`) with nonnegative reward. For every limited-liability wage and
every weak best response to it, some share in `[0, 1]` earns at least as much profit at a
principal-favorable best response to that share. Neither participation nor a zero-cost action is
assumed.

Source: *Combinatorial Contracts*, Observation 2.1 and Appendix A; *Algorithmic Contract
Theory: A Survey*, Proposition 3.9 and its proof. -/
theorem exists_linear_dominating {A : Type*} [Finite A] (M : Model A (Fin 2))
    (h₀ : M.reward 0 = 0) (hr : 0 ≤ M.reward 1) {w : Fin 2 → ℝ} {a : A}
    (hw : Model.LimitedLiability w) (ha : M.BestResponse w a) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ b, M.Selected (linearWage M α) b ∧
      M.profit w a ≤ M.profit (linearWage M α) b := by
  let p (i : A) : ℝ := (M.law i).weights 1
  let d := w 1 - w 0
  let r := M.reward 1
  let : Nonempty A := ⟨a⟩
  have hp (i : A) : 0 ≤ p i := (M.law i).weights_nonneg 1
  have gross (i : A) : M.payment M.reward i = p i * r := by
    rw [payment_fin_two, h₀, sub_zero, zero_add]
  have wage (i : A) : M.payment w i = w 0 + p i * d := payment_fin_two M w i
  have zeroProfit (i : A) : M.profit (linearWage M 0) i = p i * r := by
    rw [Model.profit, payment_linearWage, zero_mul, sub_zero, gross]
  by_cases hneg : d < 0
  · obtain ⟨b, hb⟩ := M.exists_selected (linearWage M 0)
    have hcost : M.cost b ≤ M.cost a := by
      simpa only [Model.agentUtility, payment_linearWage, zero_mul, zero_sub, neg_le_neg_iff]
        using hb.1 a
    have hprob : p a ≤ p b := by
      by_contra! h
      have hic := (M.bestResponse_iff w a).mp ha b
      rw [wage, wage] at hic
      nlinarith only [hic, hcost, mul_neg_of_pos_of_neg (sub_pos.mpr h) hneg]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, b, hb, ?_⟩
    rw [Model.profit, gross, zeroProfit]
    exact (sub_le_self _ (M.payment_nonneg hw a)).trans (mul_le_mul_of_nonneg_right hprob hr)
  by_cases hlarge : r < d
  · obtain ⟨b, hb⟩ := M.exists_selected (linearWage M 0)
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, b, hb, ?_⟩
    rw [Model.profit, gross, wage, zeroProfit]
    have hpay := mul_le_mul_of_nonneg_left hlarge.le (hp a)
    have hw₀ := hw 0
    linarith only [hpay, hw₀, mul_nonneg (hp b) hr]
  have hspread : 0 ≤ d := le_of_not_gt hneg
  have hbounded : d ≤ r := le_of_not_gt hlarge
  obtain ⟨α, hα, hαr⟩ : ∃ α ∈ Set.Icc (0 : ℝ) 1, α * r = d := by
    rcases hr.eq_or_lt with hz | hpos
    · have hd : d = 0 := le_antisymm (hbounded.trans hz.ge) hspread
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [zero_mul, hd]⟩
    · exact ⟨d / r, ⟨div_nonneg hspread hr, (div_le_one hpos).mpr hbounded⟩,
        div_mul_cancel₀ d hpos.ne'⟩
  have newWage (i : A) : M.payment (linearWage M α) i = p i * d := by
    rw [payment_linearWage, gross, mul_left_comm α, hαr]
  have ha' : M.BestResponse (linearWage M α) a := by
    refine (M.bestResponse_iff _ _).mpr fun j => ?_
    have hic := (M.bestResponse_iff w a).mp ha j
    rw [wage, wage] at hic
    rw [newWage, newWage]
    linarith only [hic]
  obtain ⟨b, hb⟩ := M.exists_selected (linearWage M α)
  refine ⟨α, hα, b, hb, le_trans ?_ (hb.2 a ha')⟩
  simp only [Model.profit, wage, newWage]
  linarith only [hw 0]

/-- With finite outcomes and a finite nonempty action set, some share in `[0, 1]` and a
principal-favorable response to it earn at least as much profit as any share in `[0, 1]` paired
with any of its weak best responses. -/
theorem exists_optimal_bounded_share {A O : Type*} [Finite A] [Nonempty A] [Fintype O]
    (M : Model A O) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ a, M.Selected (linearWage M α) a ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ b, M.BestResponse (linearWage M β) b →
        M.profit (linearWage M β) b ≤ M.profit (linearWage M α) a := by
  -- Each action's IC set is closed. Maximize over their profit images, not over a tie rule.
  let u (a : A) (α : ℝ) := M.agentUtility (linearWage M α) a
  let v (a : A) (α : ℝ) := M.profit (linearWage M α) a
  have hu (a : A) : Continuous (u a) := by
    simp only [u, Model.agentUtility, payment_linearWage]
    exact (continuous_id.mul continuous_const).sub continuous_const
  have hv (a : A) : Continuous (v a) := by
    simp only [v, Model.profit, payment_linearWage]
    exact continuous_const.sub (continuous_id.mul continuous_const)
  let feasible (a : A) : Set ℝ := Set.Icc 0 1 ∩ ⋂ b, {α | u b α ≤ u a α}
  have mem_feasible (a : A) (α : ℝ) : α ∈ feasible a ↔
      α ∈ Set.Icc (0 : ℝ) 1 ∧ M.BestResponse (linearWage M α) a := by
    simp only [feasible, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      u, Model.BestResponse]
  have hc (a : A) : IsCompact (feasible a) :=
    isCompact_Icc.inter_right (isClosed_iInter fun b => isClosed_le (hu b) (hu a))
  let profits : Set ℝ := ⋃ a, v a '' feasible a
  have hc' : IsCompact profits := isCompact_iUnion fun a => (hc a).image (hv a)
  obtain ⟨a₀, ha₀⟩ := M.exists_selected (linearWage M 0)
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hne : profits.Nonempty :=
    ⟨v a₀ 0, Set.mem_iUnion.mpr ⟨a₀, 0, (mem_feasible a₀ 0).mpr ⟨hzero, ha₀.1⟩, rfl⟩⟩
  obtain ⟨p, hp, hmax⟩ := hc'.exists_isGreatest hne
  obtain ⟨a, α, hα, rfl⟩ := Set.mem_iUnion.mp hp
  obtain ⟨hαI, ha⟩ := (mem_feasible a α).mp hα
  have hle (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (b : A)
      (hb : M.BestResponse (linearWage M β) b) : v b β ≤ v a α :=
    hmax (Set.mem_iUnion.mpr ⟨b, β, (mem_feasible b β).mpr ⟨hβ, hb⟩, rfl⟩)
  exact ⟨α, hαI, a, ⟨ha, hle α hαI⟩, hle⟩

/-- Suppose there is a finite nonempty action set and exactly two observable outcomes:
failure (outcome `0`) with reward zero and success (outcome `1`) with nonnegative reward.
Some share in `[0, 1]` satisfies limited liability and,
at a principal-favorable best response, earns at least the profit of every nonnegative wage
schedule at every weak best response to it.

Source: *Algorithmic Contract Theory: A Survey*, Proposition 3.9. -/
theorem exists_optimal_linear_contract {A : Type*} [Finite A] [Nonempty A]
    (M : Model A (Fin 2)) (h₀ : M.reward 0 = 0) (hr : 0 ≤ M.reward 1) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ a, M.Selected (linearWage M α) a ∧
      Model.LimitedLiability (linearWage M α) ∧
      ∀ w : Fin 2 → ℝ, Model.LimitedLiability w → ∀ b, M.BestResponse w b →
        M.profit w b ≤ M.profit (linearWage M α) a := by
  obtain ⟨α, hα, a, ha, hmax⟩ := exists_optimal_bounded_share M
  have hn (o : Fin 2) : 0 ≤ M.reward o := by
    fin_cases o
    · change 0 ≤ M.reward 0
      rw [h₀]
    · exact hr
  refine ⟨α, hα, a, ha, limitedLiability_linearWage M hα.1 hn, ?_⟩
  intro w hw b hb
  obtain ⟨β, hβ, c, hc, hle⟩ := exists_linear_dominating M h₀ hr hw hb
  exact hle.trans (hmax β hβ c hc.1)

/-- The cheap action costs zero and gives failure (outcome `0`) or the second success signal
(outcome `2`) with probability `1/2` each. The costly action costs `1/4` and gives the first
success signal (outcome `1`) surely. Failure pays the principal zero and either success pays one. -/
noncomputable def signalModel : Model Bool (Fin 3) where
  law a :=
    let p : Fin 3 → ℝ := if a then ![0, 1, 0] else ![1 / 2, 0, 1 / 2]
    { weights := Finsupp.equivFunOnFinite.symm p
      nonneg := by
        intro o
        change 0 ≤ _
        rw [Finsupp.equivFunOnFinite_symm_apply_apply]
        cases a <;> fin_cases o <;> norm_num [p, Fin.isValue, Matrix.cons_val, Matrix.cons_val_succ]
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.sum_univ_three]
        cases a <;> norm_num [p] }
  cost a := if a then 1 / 4 else 0
  cost_nonneg a := by cases a <;> norm_num
  reward := ![0, 1, 1]

/-- Pay `1/4` only for the first success signal, despite the two signals' equal rewards. -/
noncomputable def signalBonus : Fin 3 → ℝ := ![0, 1 / 4, 0]

private theorem signal_payments (w : Fin 3 → ℝ) :
    signalModel.payment w false = (w 0 + w 2) / 2 ∧ signalModel.payment w true = w 1 := by
  constructor
  · simp [Model.payment, expectedUtility, signalModel, Fin.sum_univ_three]
    ring
  · simp [Model.payment, expectedUtility, signalModel, Fin.sum_univ_three]

private theorem signal_gross :
    signalModel.payment signalModel.reward false = 1 / 2 ∧
    signalModel.payment signalModel.reward true = 1 := by
  constructor
  · rw [(signal_payments _).1]
    norm_num [signalModel]
  · rw [(signal_payments _).2]
    simp [signalModel]

/-- Every bounded linear share in the signal example earns at most `1/2` at any weak
best response, even if the tie is resolved in favor of the principal. -/
theorem signal_linear_profit_le {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {a : Bool}
    (ha : signalModel.BestResponse (linearWage signalModel α) a) :
    signalModel.profit (linearWage signalModel α) a ≤ 1 / 2 := by
  have hn := hα.1
  cases a
  · rw [Model.profit, payment_linearWage, signal_gross.1]
    linarith only [hn]
  · have hic := ha false
    simp only [Model.agentUtility, payment_linearWage, signal_gross.1, signal_gross.2] at hic
    change α * (1 / 2) - 0 ≤ α * 1 - 1 / 4 at hic
    rw [Model.profit, payment_linearWage, signal_gross.2]
    linarith only [hic]

/-- The selective bonus satisfies limited liability and favorably selects the costly action.
Its profit is `3/4`, strictly greater than the profit of every share in `[0, 1]` at any weak
best response. The numerical upper bound of `1/2` for those shares is `signal_linear_profit_le`. -/
theorem signal_profit_gap :
    Model.LimitedLiability signalBonus ∧ signalModel.Selected signalBonus true ∧
      signalModel.profit signalBonus true = 3 / 4 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ a, signalModel.BestResponse (linearWage signalModel α) a →
        signalModel.profit (linearWage signalModel α) a < signalModel.profit signalBonus true := by
  have hp : signalModel.payment signalBonus true = 1 / 4 := by
    rw [(signal_payments _).2]
    simp [signalBonus]
  have hq : signalModel.payment signalBonus false = 0 := by
    rw [(signal_payments _).1]
    norm_num [signalBonus]
  have hprofit : signalModel.profit signalBonus true = 3 / 4 := by
    rw [Model.profit, signal_gross.2, hp]
    norm_num
  refine ⟨?_, ⟨?_, ?_⟩, hprofit, ?_⟩
  · intro o
    fin_cases o <;> norm_num [signalBonus, Fin.isValue, Matrix.cons_val, Matrix.cons_val_succ]
  · intro b
    cases b
    · rw [Model.agentUtility, Model.agentUtility, hp, hq]
      change 0 - 0 ≤ 1 / 4 - 1 / 4
      norm_num
    · exact le_rfl
  · intro b _
    cases b
    · rw [Model.profit, signal_gross.1, hq, hprofit]
      norm_num
    · exact le_rfl
  · intro α hα a ha
    rw [hprofit]
    exact (signal_linear_profit_le hα ha).trans_lt (by norm_num)

/-- In the signal example, no limited-liability wage at any weak best response earns more
than the selective bonus at the costly action. Its feasibility, favorable selection, and profit
of `3/4` are established in `signal_profit_gap`. -/
theorem signal_profit_le {w : Fin 3 → ℝ} (hw : Model.LimitedLiability w) {a : Bool}
    (ha : signalModel.BestResponse w a) :
    signalModel.profit w a ≤ signalModel.profit signalBonus true := by
  have hz : signalModel.cost false = 0 := rfl
  have h := signalModel.profit_le_observable (signalModel.participates_of_zero_cost hw hz ha)
  rw [signal_profit_gap.2.2.1]
  cases a
  · rw [signal_gross.1, hz, sub_zero, sub_zero] at h
    exact h.trans (by norm_num)
  · rw [signal_gross.2, sub_zero] at h
    exact h.trans_eq (by norm_num [signalModel])

end Domains.Economics.BinaryContracts
