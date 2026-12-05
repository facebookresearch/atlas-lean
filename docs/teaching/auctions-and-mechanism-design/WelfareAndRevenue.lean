/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A welfare cutoff need not collect half the optimal revenue

One bidder values the item at 1 with probability 9/10 and 100 with probability 1/10.
We use the actual one-offer mechanism, with acceptance at equality. Its welfare cutoff
is half the mean value. For comparison we bound every truthful, individually rational
lottery on the two legal types, not just every posted price.
-/

namespace AtlasTeaching.Auctions.WelfareAndRevenue

open MathlibExt.GameTheory.MechanismDesign

private def value (high : Bool) : ℝ := if high then 100 else 1
private noncomputable def mean (g : Bool → ℝ) : ℝ := (9 * g false + g true) / 10
private noncomputable abbrev offer (p : ℝ) :=
  SequentialPostedPrice.mechanism (ι := Fin 1) p (Set.Ici p)
private noncomputable def q (p : ℝ) (t : Bool) := (offer p).alloc (fun _ ↦ value t) 0
private noncomputable def charge (p : ℝ) (t : Bool) := (offer p).pay (fun _ ↦ value t) 0
private noncomputable def cutoff := mean value / 2

private lemma q_eq (p : ℝ) (t : Bool) : q p t = if p ≤ value t then 1 else 0 := by
  simp [q, offer, SequentialPostedPrice.mechanism, SequentialPostedPrice.alloc_eq_ite,
    SequentialPostedPrice.Accepts]

private lemma charge_eq (p : ℝ) (t : Bool) : charge p t = if p ≤ value t then p else 0 := by
  simp [charge, offer, SequentialPostedPrice.mechanism, SequentialPostedPrice.pay,
    SequentialPostedPrice.alloc_eq_ite, SequentialPostedPrice.Accepts, mul_ite]

example : mean value = 109/10 ∧ cutoff = 109/20 ∧
    mean (fun t ↦ value t * q cutoff t) = 10 ∧ mean (charge cutoff) = 109/200 := by
  norm_num [mean, value, cutoff, q_eq, charge_eq]

-- Feasibility, legal reporting deviations, and ex-post participation at the two types.
private def admissible (x p : Bool → ℝ) : Prop :=
  (∀ t, x t ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ t s, value t * x s - p s ≤ value t * x t - p t) ∧
  (∀ t, 0 ≤ value t * x t - p t)

-- The high type may mimic the low type; the low type may opt out. These two inequalities
-- already bound actual expected revenue, even if the mechanism randomizes allocations.
private lemma upper {x p : Bool → ℝ} (h : admissible x p) : mean p ≤ 10 := by
  obtain ⟨hx, hIC, hIR⟩ := h
  have mimic := hIC true false
  have optOut := hIR false
  simp [value] at mimic optOut
  unfold mean
  linarith [(hx false).1, (hx true).2]

/-- Posting 100 attains the optimum, whereas the welfare cutoff collects only 109/200. -/
theorem benchmark : IsGreatest {R | ∃ x p, admissible x p ∧ mean p = R} 10 ∧
    mean (charge cutoff) < 10 / 2 := by
  have hp : admissible (q 100) (charge 100) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      cases t <;> norm_num [q_eq, value]
    · intro t s
      cases t <;> cases s <;> norm_num [value, q_eq, charge_eq]
    · intro t
      cases t <;> norm_num [value, q_eq, charge_eq]
  refine ⟨⟨⟨q 100, charge 100, hp, ?_⟩, ?_⟩, ?_⟩
  · norm_num [mean, charge_eq, value]
  · rintro r ⟨x, p, h, rfl⟩
    exact upper h
  · norm_num [mean, charge_eq, value, cutoff]

-- Discrete regularity is not the failed hypothesis. Along the upper quantiles the
-- revenue knots are (0,0), (1/10,10), (1,1), with decreasing slopes 100 and −10.
example : ((10 : ℝ) - 0) / (1/10 - 0) = 100 ∧ (1 - 10 : ℝ) / (1 - 1/10) = -10 := by
  norm_num

end AtlasTeaching.Auctions.WelfareAndRevenue
