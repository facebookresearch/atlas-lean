/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Sampling.VertexSamplingEdges
import Mathlib.Tactic.NormNum

/-! # Edge growth and the mean-square consistency criterion -/

open Finset Filter MathlibExt.Probability.Sampling.VertexSampling
open scoped Topology

namespace MathlibExtTest.VertexSamplingConsistency

private def matching (k : ℕ) : Finset (Finset ℕ) :=
  (range k).image fun i => {2 * i, 2 * i + 1}

private def star (k : ℕ) : Finset (Finset ℕ) := (range k).image fun i => {0, i + 1}

-- Equally many edges, different wedge growth: the star has k(k-1) ordered wedges.
example : [1, 2, 4, 8].map (fun k => ((matching k).card, orderedWedges (matching k))) =
    [(1, 0), (2, 0), (4, 0), (8, 0)] := by decide

example : [1, 2, 4, 8].map (fun k => ((star k).card, orderedWedges (star k))) =
    [(1, 0), (2, 2), (4, 12), (8, 56)] := by decide

-- An importing client: all growing matchings satisfy the wedge hypothesis, regardless of
-- how many isolated vertices are also present. It is disjointness, not sparsity, that is used.
private theorem no_wedges {U : Finset ℕ} {E : Finset (Finset ℕ)} (hE : E ⊆ U.powersetCard 2)
    (hm : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint e f) : orderedWedges E = 0 := by
  unfold orderedWedges
  apply sum_eq_zero
  intro e he
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨hf, hthree⟩ := mem_filter.mp hf
  have h₂ := (mem_powersetCard.mp (hE he)).2
  by_cases h : e = f
  · subst f
    simp [h₂] at hthree
  · rw [card_union_of_disjoint (hm e he f hf h), h₂, (mem_powersetCard.mp (hE hf)).2] at hthree
    omega

example (U : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (hE : ∀ i, E i ⊆ (U i).powersetCard 2)
    (hm : ∀ i, ∀ e ∈ E i, ∀ f ∈ E i, e ≠ f → Disjoint e f)
    (hn : Tendsto (fun i => (U i).card) atTop atTop)
    (hL : Tendsto (fun i => (E i).card) atTop atTop)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    Tendsto (fun i => expectation (U i) p (fun S =>
      (estimate (U i).card 2 (edgeWeight (E i)) S / (E i).card - 1) ^ 2)) atTop (𝓝 0) := by
  apply tendsto_relative_edge_mse (α := fun _ => ℕ) U E hE hp hp' hn hL
  have hw (i : ℕ) := no_wedges (hE i) (hm i)
  simpa only [hw, Nat.cast_zero, zero_div] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

-- One edge on two vertices: a fair sample misses it with probability 3/4. On precisely
-- those undersized samples the actual ratio estimator is zero despite the positive target.
private def two : Finset ℕ := {0, 1}

example : expectation two (1 / 2) (fun S => if S.card < 2 then 1 else 0) = 3 / 4 ∧
    ∀ S : Finset ℕ, S.card < 2 → estimate two.card 2 (edgeWeight {two}) S = 0 := by
  constructor
  · have hs : two.powerset = {∅, {0}, {1}, two} := by decide
    rw [expectation_eq_sum_powerset, hs, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, show two.card = 2 by decide]
    norm_num
  · intro S hS
    simp [estimate, scale, Nat.not_le.mpr hS]

end MathlibExtTest.VertexSamplingConsistency
