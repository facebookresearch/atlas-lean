/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Economics.MinimumAgencyPayment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exercises for the finite min-pay LP, including feasible but nonoptimal wages. -/

namespace DomainsTest.Economics.MinimumAgencyPayment

open Convexity MathlibExt.Economics.ExpectedUtility Domains.Economics.HiddenAction
open scoped Matrix

/-- Either action reveals itself in the outcome. The high action costs one and yields four. -/
private noncomputable def technology : Model Bool Bool where
  law := fun a => StdSimplex.single a
  cost := fun a => if a then 1 else 0
  cost_nonneg := fun a => by cases a <;> norm_num
  reward := fun o => if o then 4 else 0

private def wage (low high : ℝ) : Bool → ℝ := fun o => if o then high else low

private theorem payment_eq (w : Bool → ℝ) (a : Bool) : technology.payment w a = w a :=
  expectedUtility_single w a

private theorem liability {low high : ℝ} (hl : 0 ≤ low) (hh : 0 ≤ high) :
    Model.LimitedLiability (wage low high) := by
  intro o
  cases o
  · exact hl
  · exact hh

private theorem high_bestResponse_iff (w : Bool → ℝ) : technology.BestResponse w true ↔
    w false + 1 ≤ w true := by
  constructor
  · intro h
    have hlow := h false
    simp only [Model.agentUtility, payment_eq] at hlow
    norm_num [technology] at hlow
    linarith
  · intro h a
    cases a
    · simp only [Model.agentUtility, payment_eq]
      norm_num [technology]
      linarith
    · exact le_rfl

-- The rival row and objective have the signs of a maximization LP.
example : ((technology.minPayMatrix true).mulVec (wage 0 2)) ⟨false, by decide⟩ = -2 ∧
    technology.minPayBound true ⟨false, by decide⟩ = -1 ∧
    technology.minPayObjective true ⬝ᵥ wage 0 2 = -2 := by
  rw [Model.minPayMatrix_mulVec, Model.minPayObjective_dotProduct]
  simp only [Model.minPayBound, payment_eq]
  norm_num [technology, wage]

private theorem high_participates_iff (w : Bool → ℝ) (outside : ℝ) :
    technology.Participates outside w true ↔ outside + 1 ≤ w true := by
  simp only [Model.Participates, Model.agentUtility, payment_eq, le_sub_iff_add_le]
  rfl

private theorem cheapest : technology.IsMinPay 0 (wage 0 1) true := by
  refine ⟨⟨liability (by norm_num) (by norm_num), (high_bestResponse_iff _).2 (by norm_num [wage]),
    (high_participates_iff _ _).2 (by norm_num [wage])⟩, ?_⟩
  intro v hv hb _
  have h := (high_bestResponse_iff v).1 hb
  have hn := hv false
  simp only [payment_eq, wage, ite_true]
  linarith

-- The same target is feasible at a larger wage, but that wage does not minimize payment.
example :
    ((∀ o, 0 ≤ wage 0 2 o) ∧ ∀ j, ((technology.minPayMatrix true).mulVec (wage 0 2)) j ≤
       technology.minPayBound true j) ∧ ¬ technology.IsMinPay 0 (wage 0 2) true := by
  refine ⟨(technology.minPay_feasible_iff _ _).2
    ⟨liability (by norm_num) (by norm_num), (high_bestResponse_iff _).2 (by norm_num [wage])⟩, ?_⟩
  intro h
  have hle := h.2 _ cheapest.1.1 cheapest.1.2.1 cheapest.1.2.2
  norm_num [payment_eq, wage] at hle

-- Accepting the IC-only point at positive reservation utility would be wrong: its IR row fails.
example : ¬ ((∀ o, 0 ≤ wage 0 1 o) ∧
    ∀ j, ((technology.minPayIRMatrix true).mulVec (wage 0 1)) j ≤
      technology.minPayIRBound 1 true j) := by
  intro h
  have hrow := h.2 none
  change (technology.minPayObjective true ⬝ᵥ wage 0 1) ≤ -(1 + technology.cost true) at hrow
  rw [Model.minPayObjective_dotProduct, payment_eq] at hrow
  norm_num [technology, wage] at hrow

-- The explicit-IR LP is feasible at a larger wage and its minimum expected payment is two.
example : technology.IsMinPay 1 (wage 0 2) true := by
  refine ⟨⟨liability (by norm_num) (by norm_num), (high_bestResponse_iff _).2 (by norm_num [wage]),
    (high_participates_iff _ _).2 (by norm_num [wage])⟩, ?_⟩
  intro v _ _ hp
  have h := (high_participates_iff v 1).1 hp
  norm_num at h
  simpa [payment_eq, wage] using h

/-- Change only observability: both actions now induce the same outcome law. -/
private noncomputable def sameLaw : Model Bool Bool :=
  { technology with law := fun _ => StdSimplex.single false }

-- The costly target has no feasible point: the cheaper rival's row reads `0 ≤ -1`.
example : ¬ ∃ w : Bool → ℝ,
    (∀ o, 0 ≤ w o) ∧
      ∀ j, ((sameLaw.minPayMatrix true).mulVec w) j ≤ sameLaw.minPayBound true j := by
  rintro ⟨w, _, h⟩
  have hrow := h ⟨false, by decide⟩
  rw [Model.minPayMatrix_mulVec, Model.minPayBound] at hrow
  have hpay : sameLaw.payment w false = sameLaw.payment w true := rfl
  rw [hpay, sub_self] at hrow
  norm_num [sameLaw, technology] at hrow

-- At the cheap wage both actions are best replies, but only high is favorable.
example : technology.BestResponse (wage 0 1) false ∧ technology.Selected (wage 0 1) true ∧
    ¬ technology.Selected (wage 0 1) false := by
  have hhigh := cheapest.1.2.1
  have htie : technology.agentUtility (wage 0 1) false =
      technology.agentUtility (wage 0 1) true := by
    simp only [Model.agentUtility, payment_eq]
    norm_num [technology, wage]
  have hlow : technology.BestResponse (wage 0 1) false := fun j => htie ▸ hhigh j
  have hprofit : technology.profit (wage 0 1) false < technology.profit (wage 0 1) true := by
    simp only [Model.profit, payment_eq]
    norm_num [technology, wage]
  refine ⟨hlow, ⟨hhigh, fun j _ => ?_⟩, fun hs => hprofit.not_ge (hs.2 true hhigh)⟩
  cases j
  · exact hprofit.le
  · exact le_rfl

-- The global LP theorem attains profit three, not merely a feasible pair.
example : ∃ (a : Bool) (w : Bool → ℝ),
    technology.IsMinPay 0 w a ∧ technology.Selected w a ∧ technology.profit w a = 3 := by
  obtain ⟨a, w, hmin, hsel, hmax⟩ :=
    technology.exists_optimal_contract_of_zero_cost (z := false) rfl
  refine ⟨a, w, hmin, hsel, le_antisymm ?_ ?_⟩
  · cases a
    · have hw := hmin.1.1 false
      simp only [Model.profit, payment_eq]
      norm_num [technology]
      linarith
    · have hw := hmin.1.1 false
      have hb := (high_bestResponse_iff w).1 hmin.1.2.1
      simp only [Model.profit, payment_eq]
      norm_num [technology]
      linarith
  · have h := hmax true _ cheapest.1.1 cheapest.1.2.1
    simp only [Model.profit, payment_eq] at h ⊢
    norm_num [technology, wage] at h ⊢
    exact h

-- Without finitely many actions the profit supremum need not be attained. An action is its
-- success probability in [0,1); effort is free, success pays one, and failure pays zero.
private noncomputable def improving : Model (Set.Ico (0 : ℝ) 1) Bool where
  law a := mix a.val a.property.1 a.property.2.le (.single true) (.single false)
  cost _ := 0
  cost_nonneg _ := le_rfl
  reward o := if o then 1 else 0

example (a : Set.Ico (0 : ℝ) 1) (w : Bool → ℝ) (hw : Model.LimitedLiability w) :
    ∃ j, improving.BestResponse (fun _ => 0) j ∧
      improving.profit w a < improving.profit (fun _ => 0) j := by
  let j : Set.Ico (0 : ℝ) 1 := ⟨(a.val + 1) / 2, by
    constructor <;> linarith [a.property.1, a.property.2]⟩
  refine ⟨j, ?_, ?_⟩
  · intro k
    simp only [Model.agentUtility, Model.payment_const]
    exact le_rfl
  · have gross (k : Set.Ico (0 : ℝ) 1) : improving.payment improving.reward k = k.val := by
      simp [Model.payment, improving, expectedUtility_mix, expectedUtility_single]
    have hn := improving.payment_nonneg hw a
    rw [Model.profit, Model.profit, gross, gross, Model.payment_const]
    change a.val - improving.payment w a < (a.val + 1) / 2 - 0
    linarith [a.property.2]

end DomainsTest.Economics.MinimumAgencyPayment
