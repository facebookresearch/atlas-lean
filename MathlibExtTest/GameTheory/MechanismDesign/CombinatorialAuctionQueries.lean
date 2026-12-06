/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionQueries
import Mathlib.Tactic.NormNum

/-! End-to-end query examples: different bundle values, a unique maximum and a dual violation. -/

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

private def value (S : Finset Unit) : ℝ := if () ∈ S then 7 else 0
private def price (_ : Unit) : ℝ := 3

private theorem bundle_cases (S : Finset Unit) : S = ∅ ∨ S = {()} := by
  have hs := Finset.mem_univ S
  rw [show (Finset.univ : Finset (Finset Unit)) = {∅, {()}} by decide] at hs
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hs

private theorem demand_unique (S : Finset Unit) : S ∈ demand value price ↔ S = {()} := by
  constructor
  · intro h
    rcases bundle_cases S with rfl | rfl
    · have hh := h {()}
      norm_num [value, price] at hh
    · rfl
  · rintro rfl T
    rcases bundle_cases T with rfl | rfl <;> norm_num [value, price]

-- The query result is the legal bundle and cached surplus, not the raw value seven.
example : (queryTable value price).argmax Prod.snd = some ({()}, 4) := by
  obtain ⟨S, hS, hs⟩ := queryTable_argmax value price
  rw [(demand_unique S).1 hS] at hs
  norm_num [value, price] at hs ⊢
  exact hs

example : (queryTable value price).length = 2 := by simp [queryTable_length]

-- A dual utility of three misses the actual net surplus by one.
example : ((fun _ : Unit => (3 : ℝ)), price) ∉
    (configurationLP (fun _ : Unit => value)).dualFeasible := by
  intro h
  have hu := ((mem_dualFeasible_iff ..).1 h).2.2 () {()}
  norm_num [value, price] at hu

-- One demanded bundle suffices to certify feasibility at the tight dual price.
example : ((fun _ : Unit => (4 : ℝ)), price) ∈
    (configurationLP (fun _ : Unit => value)).dualFeasible := by
  apply (dualFeasible_iff_of_mem_demand _ _ _ (fun _ => {()}) (by norm_num)
    (by simp [price]) (fun _ => (demand_unique _).2 rfl)).2
  norm_num [value, price]

-- Both maximizers of a tied query certify the same tight dual bound.
example (S : Finset Unit) : S ∈ demand (fun T => ∑ _j ∈ T, (3 : ℝ)) price ∧
    ((fun _ : Unit => (0 : ℝ)), price) ∈
      (configurationLP (fun (_ : Unit) T => ∑ _j ∈ T, (3 : ℝ))).dualFeasible := by
  have hd : ∀ R : Finset Unit, R ∈ demand (fun T => ∑ _j ∈ T, (3 : ℝ)) price := by
    intro R T
    simp [price]
  refine ⟨hd S, ?_⟩
  apply (dualFeasible_iff_of_mem_demand _ _ _ (fun _ => S) (by simp)
    (by simp [price]) (fun _ => hd S)).2
  simp [price]

-- A negative utility can pass every bundle inequality and still fail dual feasibility.
example : (∀ S : Finset Empty, (-1 : ℝ) - (∑ _j ∈ S, (0 : ℝ)) ≤ -1) ∧
    ((fun _ : Unit => (-1 : ℝ)), fun _ : Empty => (0 : ℝ)) ∉
      (configurationLP (fun (_ : Unit) (_ : Finset Empty) => (-1 : ℝ))).dualFeasible := by
  refine ⟨by simp, fun h => ?_⟩
  have h₀ := ((mem_dualFeasible_iff ..).1 h).1 ()
  norm_num at h₀

-- With no items an exact query still reads the empty-bundle row.
example (v : Finset Empty → ℝ) (p : Empty → ℝ) : (queryTable v p).length = 1 := by
  simp [queryTable_length]

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
