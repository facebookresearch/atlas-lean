/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Networking.MaxMinFairness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for bottleneck links and max-min fair rate allocations -/

namespace Cslib.Algorithms.Networking

/-! ## One link of capacity 2 shared by two sources -/

private def sharedLink : RateNetwork 1 2 where
  capacity := fun _ => 2
  routing := fun _ _ => 1
  capacity_pos := fun _ => by norm_num
  routing_nonneg := fun _ _ => by norm_num

private theorem mem_sharedLink (x : Fin 2 → ℝ) :
    x ∈ sharedLink.feasible ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := by
  simp [RateNetwork.mem_feasible_iff, sharedLink, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

-- The equal split is max-min fair: the link is a bottleneck for both sources.
example : sharedLink.IsMaxMinFair ![1, 1] := by
  refine (sharedLink.isMaxMinFair_iff_forall_exists_isBottleneck
    (by norm_num [mem_sharedLink])).2 fun s => ⟨0, ?_, ?_, fun s' _ => ?_⟩
  · norm_num [RateNetwork.saturated_iff, sharedLink, Fin.sum_univ_two]
  · simp [RateNetwork.mem_route_iff, sharedLink]
  · fin_cases s <;> fin_cases s' <;> simp

-- Giving everything to the first source is feasible but not max-min fair: the second source has
-- no bottleneck link, as the first source on the saturated link has a larger rate.
example : ![2, 0] ∈ sharedLink.feasible ∧ ¬ sharedLink.IsMaxMinFair ![2, 0] := by
  have hx : ![2, 0] ∈ sharedLink.feasible := by norm_num [mem_sharedLink]
  refine ⟨hx, fun h => ?_⟩
  obtain ⟨l, -, -, hmax⟩ :=
    (sharedLink.isMaxMinFair_iff_forall_exists_isBottleneck hx).1 h 1
  have := hmax 0 (by simp [RateNetwork.mem_route_iff, sharedLink])
  norm_num at this

-- Directly from the definition: moving rate from the second source to the first one shows that
-- `![2, 0]` is not max-min fair.
example : ¬ sharedLink.IsMaxMinFair ![2, 0] := by
  rintro ⟨-, h⟩
  obtain ⟨s', hs'le, hs'lt⟩ := h ![1, 1] (by norm_num [mem_sharedLink]) 1 (by simp)
  revert hs'le hs'lt
  fin_cases s' <;> norm_num

/-! ## A source on no link

A source that uses no link has no bottleneck link, so no allocation is max-min fair. -/

private def idleSource : RateNetwork 1 2 where
  capacity := fun _ => 1
  routing := fun _ s => if s = 0 then 1 else 0
  capacity_pos := fun _ => by norm_num
  routing_nonneg := fun _ s => by split_ifs <;> norm_num

example (x : Fin 2 → ℝ) (hx : x ∈ idleSource.feasible) : ¬ idleSource.IsMaxMinFair x := by
  intro h
  obtain ⟨l, -, hl, -⟩ := (idleSource.isMaxMinFair_iff_forall_exists_isBottleneck hx).1 h 1
  simp [RateNetwork.mem_route_iff, idleSource] at hl

/-! ## Two links of capacity 10

One source crosses both links, one source uses only the first link and nine sources use only
the second link. Source `0` is the source on both links, source `1` the source on the first link,
and sources `2, …, 10` the nine sources on the second link. -/

private def twoLinks : RateNetwork 2 11 where
  capacity := fun _ => 10
  routing := fun l s => if l = 0 then (if s.val ≤ 1 then 1 else 0) else (if s.val = 1 then 0 else 1)
  capacity_pos := fun _ => by norm_num
  routing_nonneg := fun l s => by split_ifs <;> norm_num

-- The rates `1` for the source on both links and for each of the nine, and `9` for the source on
-- the first link.
private def twoLinksRates : Fin 11 → ℝ := fun s => if s = 1 then 9 else 1

private theorem twoLinks_load (l : Fin 2) :
    ∑ s, twoLinks.routing l s * twoLinksRates s = 10 := by
  fin_cases l <;>
    simp [twoLinks, twoLinksRates, Fin.sum_univ_succ] <;> norm_num

private theorem twoLinksRates_mem_feasible : twoLinksRates ∈ twoLinks.feasible := by
  refine twoLinks.mem_feasible_iff.2 ⟨fun s => ?_, fun l => (twoLinks_load l).le⟩
  simp only [twoLinksRates]
  split_ifs <;> norm_num

-- The allocation is max-min fair: the first link is a bottleneck for source `1` and the second
-- link for every other source.
example : twoLinks.IsMaxMinFair twoLinksRates := by
  refine (twoLinks.isMaxMinFair_iff_forall_exists_isBottleneck
    twoLinksRates_mem_feasible).2 fun s => ?_
  by_cases hs : s = 1
  · subst hs
    refine ⟨0, (RateNetwork.saturated_iff _).2 (twoLinks_load 0),
      by simp [RateNetwork.mem_route_iff, twoLinks], fun s' _ => ?_⟩
    simp only [twoLinksRates]
    split_ifs <;> norm_num
  · refine ⟨1, (RateNetwork.saturated_iff _).2 (twoLinks_load 1), ?_, fun s' hs' => ?_⟩
    · have hs1 : s.val ≠ 1 := fun h => hs (Fin.ext h)
      simp [RateNetwork.mem_route_iff, twoLinks, hs1]
    · have hs'1 : s' ≠ 1 := by
        rintro rfl
        simp [RateNetwork.mem_route_iff, twoLinks] at hs'
      simp [twoLinksRates, hs, hs'1]

end Cslib.Algorithms.Networking
