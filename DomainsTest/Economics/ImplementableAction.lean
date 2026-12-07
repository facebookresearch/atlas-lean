/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ImplementableAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Equal-cost and genuinely mixed witnesses for weak implementability -/

namespace DomainsTest.Economics.ImplementableAction

open Convexity Domains.Economics.HiddenAction MathlibExt.Economics.ExpectedUtility

private noncomputable def half {X : Type*} (p q : StdSimplex ℝ X) : StdSimplex ℝ X :=
  mix (1 / 2) (by norm_num) (by norm_num) p q

private theorem expect_half {X : Type*} [Fintype X] (f : X → ℝ) (p q : StdSimplex ℝ X) :
    expectedUtility f (half p q) = 1 / 2 * expectedUtility f p + 1 / 2 * expectedUtility f q := by
  rw [half, expectedUtility_mix]
  ring

private theorem weight_half {X : Type*} (p q : StdSimplex ℝ X) (x : X) :
    (half p q).weights x = 1 / 2 * p.weights x + 1 / 2 * q.weights x := by
  rw [half, mix_weights]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- Target 0 tosses a fair coin. Rivals 1 and 2 produce opposite deterministic outcomes,
with action costs 0 and 1. The target cost is the parameter `c`. -/
private noncomputable def toy (c : ℝ) (hc : 0 ≤ c) : Model (Fin 3) Bool where
  law := Fin.cases (half (.single false) (.single true))
    (fun k : Fin 2 => .single (k == 1))
  cost := Fin.cases c (fun k : Fin 2 => if k = 0 then 0 else 1)
  cost_nonneg := fun j => Fin.cases hc (fun k => by
    change (0 : ℝ) ≤ if k = 0 then 0 else 1
    split <;> norm_num) j
  reward := fun o => if o then 1 else 0

private def lower : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
private def upper : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
private noncomputable def rivals : StdSimplex ℝ {j : Fin 3 // j ≠ 0} :=
  half (.single lower) (.single upper)

open Classical in
private theorem rivals_match (c : ℝ) (hc : 0 ≤ c) (o : Bool) :
    expectedUtility (fun j => ((toy c hc).law j.val).weights o) rivals =
      ((toy c hc).law 0).weights o := by
  rw [rivals, expect_half, expectedUtility_single, expectedUtility_single]
  exact (weight_half (StdSimplex.single false) (StdSimplex.single true) o).symm

open Classical in
private theorem rivals_cost (c : ℝ) (hc : 0 ≤ c) :
    expectedUtility (fun j => (toy c hc).cost j.val) rivals = 1 / 2 := by
  rw [rivals, expect_half, expectedUtility_single, expectedUtility_single]
  change (1 / 2 : ℝ) * 0 + 1 / 2 * 1 = 1 / 2
  norm_num

private theorem rival_cost_eq_success (c : ℝ) (hc : 0 ≤ c) (j : {j : Fin 3 // j ≠ 0}) :
    (toy c hc).cost j.val = ((toy c hc).law j.val).weights true := by
  obtain ⟨j, hj⟩ := j
  fin_cases j
  · exact (hj rfl).elim
  · change 0 = (StdSimplex.single false : StdSimplex ℝ Bool).weights true
    simp [StdSimplex.weights_single]
  · change 1 = (StdSimplex.single true : StdSimplex ℝ Bool).weights true
    simp [StdSimplex.weights_single]

private theorem target_success (c : ℝ) (hc : 0 ≤ c) :
    ((toy c hc).law 0).weights true = 1 / 2 := by
  change (half (.single false) (.single true)).weights true = (1 / 2 : ℝ)
  rw [weight_half, StdSimplex.weights_single, StdSimplex.weights_single]
  norm_num [Finsupp.single_apply]

open Classical in
/-- At target cost `1/2`, the matching lottery ties the target's cost and is no obstruction.
Any matching lottery has cost `1/2`, because on the rivals cost equals success probability. -/
theorem equalCost_rivalMixture :
    let M := toy (1 / 2) (by norm_num)
    (∀ o, expectedUtility (fun j => (M.law j.val).weights o) rivals = (M.law 0).weights o) ∧
      expectedUtility (fun j => M.cost j.val) rivals = M.cost 0 ∧ M.WeaklyImplementable 0 := by
  dsimp only
  refine ⟨rivals_match _ _, rivals_cost _ _, ?_⟩
  apply ((toy (1 / 2) (by norm_num)).weaklyImplementable_iff_no_cheaperRivalMixture 0).2
  rintro ⟨μ, hm, hcheap⟩
  have heq := funext (rival_cost_eq_success (1 / 2) (by norm_num))
  have h := hm true
  rw [← heq, target_success] at h
  rw [h] at hcheap
  exact (lt_irrefl (1 / 2 : ℝ)) hcheap

/-- The concrete wage `(0, 1)` is nonnegative and all three actions tie at utility zero. -/
theorem equalCost_wage :
    let M := toy (1 / 2) (by norm_num)
    let w : Bool → ℝ := fun o => if o then 1 else 0
    Model.LimitedLiability w ∧ ∀ j, M.agentUtility w j = 0 := by
  dsimp only
  constructor
  · intro o
    cases o <;> norm_num
  · intro j
    fin_cases j
    · change expectedUtility _ (half (.single false) (.single true)) - (1 / 2 : ℝ) = 0
      rw [expect_half, expectedUtility_single, expectedUtility_single]
      norm_num
    · change expectedUtility _ (StdSimplex.single false) - (0 : ℝ) = 0
      rw [expectedUtility_single]
      norm_num
    · change expectedUtility _ (StdSimplex.single true) - (1 : ℝ) = 0
      rw [expectedUtility_single]
      norm_num

private theorem noEquivalentRival (c : ℝ) (hc : 0 ≤ c) (j : Fin 3) (hj : j ≠ 0) :
    (toy c hc).law j ≠ (toy c hc).law 0 := by
  intro h
  have hcost : (toy c hc).cost j = 1 / 2 := by
    rw [rival_cost_eq_success c hc ⟨j, hj⟩, h, target_success]
  fin_cases j
  · exact hj rfl
  · change (0 : ℝ) = 1 / 2 at hcost
    norm_num at hcost
  · change (1 : ℝ) = 1 / 2 at hcost
    norm_num at hcost

open Classical in
/-- At target cost `1`, both rivals receive positive mass, and the mixture replicates
both outcome probabilities at lower cost. Neither rival alone matches the target. -/
theorem genuinelyMixed_obstruction :
    let M := toy 1 zero_le_one
    (∀ o, expectedUtility (fun j => (M.law j.val).weights o) rivals = (M.law 0).weights o) ∧
      expectedUtility (fun j => M.cost j.val) rivals < M.cost 0 ∧
      0 < rivals.weights lower ∧ 0 < rivals.weights upper ∧
      (∀ j, j ≠ 0 → M.law j ≠ M.law 0) ∧ ¬M.WeaklyImplementable 0 := by
  dsimp only
  have hcost : expectedUtility (fun j => (toy 1 zero_le_one).cost j.val) rivals <
      (toy 1 zero_le_one).cost 0 := by
    rw [rivals_cost]
    change (1 / 2 : ℝ) < 1
    norm_num
  have hne : lower ≠ upper := by decide
  refine ⟨rivals_match _ _, hcost, ?_, ?_, noEquivalentRival _ _, ?_⟩
  · norm_num [rivals, weight_half, StdSimplex.weights_single, Finsupp.single_apply, hne.symm]
  · norm_num [rivals, weight_half, StdSimplex.weights_single, Finsupp.single_apply, hne]
  · intro h
    refine ((toy 1 zero_le_one).weaklyImplementable_iff_no_cheaperRivalMixture 0).1 h
      ⟨rivals, fun o => ?_, ?_⟩
    -- The concrete sums use a computable enumeration of the same rival subtype.
    · convert rivals_match 1 zero_le_one o using 1
      congr 1
      exact Subsingleton.elim _ _
    · convert hcost using 2

/-- A one-action model has no rival mixture, even if the action is costly. -/
theorem soleAction_weaklyImplementable (M : Model Unit Bool) : M.WeaklyImplementable () := by
  apply (M.weaklyImplementable_iff_no_cheaperRivalMixture ()).2
  rintro ⟨μ, _⟩
  have htotal := μ.total_of_fintype
  have : IsEmpty {j : Unit // j ≠ ()} := ⟨fun j => j.property (Subsingleton.elim _ _)⟩
  simp at htotal

end DomainsTest.Economics.ImplementableAction
