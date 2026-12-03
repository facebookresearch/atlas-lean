/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
import Mathlib.Data.List.OfFn

/-!
# Coincidence of small ranked tree shapes

Under random joining the labeled histories are uniform, but the shapes obtained by forgetting
leaf labels are not. To avoid enumerating the square of the history space, group the histories
by their F matrix and sum the squares of the resulting fiber sizes. The F matrix retains the
order of internal events, unlike a cherry count or an unranked shape.

Source: Disanto and Wiehe, *Exact enumeration of cherries and pitchforks in ranked trees under
the coalescent model*, Proposition 1 and the examples preceding §3.1.2 (p. 10),
[arXiv:1112.1295v3](https://arxiv.org/abs/1112.1295v3).
-/

public section

open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

open Finset

private def key {n : ℕ} (h : RankedHistory n) := List.ofFn fun i => List.ofFn (h.fMatrix i)

private theorem key_eq_iff {n : ℕ} (a b : RankedHistory n) :
    key a = key b ↔ a.fMatrix = b.fMatrix := by
  refine ⟨fun e => ?_, fun e => by simp [key, e]⟩
  ext i j
  have h := congrFun (List.ofFn_inj.mp e) i
  exact congrFun (List.ofFn_inj.mp h) j

private def matchingPairs {β : Type} [DecidableEq β] (l : Multiset β) : ℕ :=
  ∑ b ∈ l.toFinset, l.count b ^ 2

private theorem matchingPairs_eq {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) :
    (univ.filter (fun p : α × α => f p.1 = f p.2)).card = matchingPairs (univ.val.map f) := by
  classical
  let pairs := univ.filter (fun p : α × α => f p.1 = f p.2)
  let fiber (b : β) := univ.filter (fun a : α => f a = b)
  have he (b : β) : pairs.filter (fun p => f p.1 = b) = fiber b ×ˢ fiber b := by
    ext p
    simp only [pairs, fiber, mem_filter, mem_univ, true_and, mem_product]
    exact ⟨fun ⟨e, h⟩ => ⟨h, e.symm.trans h⟩, fun ⟨h, h'⟩ => ⟨h.trans h'.symm, h⟩⟩
  have h := card_eq_sum_card_fiberwise (s := pairs) (t := univ.image f) (f := fun p => f p.1)
    (fun p _ => mem_image_of_mem f (mem_univ p.1))
  rw [h, matchingPairs, Multiset.toFinset_map, Finset.val_toFinset]
  apply sum_congr rfl
  intro b _
  rw [he, card_product, pow_two, Multiset.count_map]
  simp [fiber, Finset.card_def, Finset.filter_val, eq_comm]

private theorem coincidence_grouped (n : ℕ) : coincidence n =
    (matchingPairs (univ.val.map (key (n := n))) : ℚ) / (Fintype.card (RankedHistory n) : ℚ)^2 := by
  unfold coincidence
  simp_rw [← key_eq_iff, matchingPairs_eq]

/-- For two leaves, both independent histories give the same ranked shape. -/
theorem coincidence_two : coincidence 2 = 1 := by decide +kernel

/-- For three leaves, forgetting the labels again gives one ranked shape. -/
theorem coincidence_three : coincidence 3 = 1 := by decide +kernel

/-- Two independently generated four-leaf ranked shapes coincide with probability `5/9`,
the sum of the squares of the two shape masses `2/3` and `1/3`. -/
theorem coincidence_four : coincidence 4 = 5 / 9 := by decide +kernel

/-- Two independently generated five-leaf ranked shapes coincide with probability `2/9`. -/
theorem coincidence_five : coincidence 5 = 2 / 9 := by
  rw [coincidence_grouped]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction traverses 2700 histories, grouped by their ranked shape.
/-- Two independently generated six-leaf ranked shapes coincide with probability `16/225`. -/
theorem coincidence_six : coincidence 6 = 16 / 225 := by
  rw [coincidence_grouped, card_rankedHistory]
  have hc : matchingPairs (univ.val.map (key (n := 6))) = 518400 := by decide +kernel
  rw [hc]
  decide +kernel

end Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
