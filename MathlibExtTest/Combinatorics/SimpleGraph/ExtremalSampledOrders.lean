/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import MathlibExt.Combinatorics.SimpleGraph.ExtremalSampledOrders
import MathlibExt.Combinatorics.SimpleGraph.FreeMapNoIsolated

namespace MathlibExtTest.Combinatorics.SimpleGraph.ExtremalSampledOrders

open Filter _root_.SimpleGraph
open scoped Classical

private def sampleOrder (j : ℕ) : ℕ :=
  if j = 0 then 1 else if j % 2 = 1 then j + 5 else j + 2

-- The prefix is 1, 6, 4, 8. The first jump can violate the bound, and the dip means that
-- the predecessor at the crossing of 7 is 4, not the largest earlier order (6).
example : 2 * sampleOrder 0 < sampleOrder 1 ∧
    sampleOrder 2 < sampleOrder 1 ∧ sampleOrder 2 ≤ 7 ∧
    7 < sampleOrder 3 ∧ sampleOrder 3 = 2 * sampleOrder 2 := by decide

-- A target can equal the lower endpoint, and no index samples the odd order 7.
example : sampleOrder 2 = 4 ∧ 4 < sampleOrder 3 := by decide

example (j : ℕ) : sampleOrder j ≠ 7 := by
  unfold sampleOrder
  split
  · decide
  · split <;> omega

-- The dips continue arbitrarily far out, not just before an eventual threshold.
example (a : ℕ) : ∃ j ≥ a, sampleOrder (j + 1) < sampleOrder j := by
  refine ⟨2 * a + 1, by omega, ?_⟩
  have hodd : (2 * a + 1) % 2 = 1 := by omega
  have heven : ¬ (2 * a + 1 + 1) % 2 = 1 := by omega
  simp only [sampleOrder, ite_eq_right (by omega : 2 * a + 1 + 1 ≠ 0),
    ite_eq_right (by omega : 2 * a + 1 ≠ 0), ite_eq_right heven, ite_eq_left hodd]
  omega

private def pad : Fin 4 ↪ Fin 7 := Fin.castLEEmb (by decide)

private def paddedHost : SimpleGraph (Fin 7) := (turanGraph 4 2).map pad

-- The two parts of K₂,₂ yield four edges, and the new vertices have no incident edges.
private theorem paddedHost_edges : paddedHost.edgeFinset.card = 4 := by
  have h₄ : turanNumber 4 2 = 4 := by
    rw [turanNumber_two]
    decide
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card]
  simpa only [paddedHost, edgeFinset_card, ← Nat.card_eq_fintype_card] using
    (card_edgeFinset_map pad (turanGraph 4 2)).trans h₄

example (v w : Fin 7) (hv : 4 ≤ v.val) : ¬ paddedHost.Adj v w := by
  intro h
  obtain ⟨u, _, _, hu, _⟩ := (map_adj pad _ v w).mp h
  have huv : u.val = v.val := congrArg Fin.val hu
  omega

-- Check triangle-freeness via Mathlib's clique API, independently of the new padding lemma.
private theorem paddedHost_free : (⊤ : SimpleGraph (Fin 3)).Free paddedHost := by
  apply CliqueFree.free_top_fin
  exact cliqueFree_map_iff.mpr (turanGraph_cliqueFree (by decide : 0 < 2))

example : (⊤ : SimpleGraph (Fin 3)).Free paddedHost :=
  free_map_of_no_isolated _ (fun v => ⟨v + 1, by simp⟩) pad
    (CliqueFree.free_top_fin (turanGraph_cliqueFree (by decide : 0 < 2)))

-- At the unsampled order 7, the four retained edges suffice for the transferred bound
-- 7/2, but not for the sampled bound 7 itself. Neither new theorem is used here.
example : (7 : ℝ) / 2 ≤ (extremalNumber 7 (⊤ : SimpleGraph (Fin 3)) : ℝ) := by
  have h₄ : 4 ≤ extremalNumber 7 (⊤ : SimpleGraph (Fin 3)) := by
    simpa only [paddedHost_edges, Fintype.card_fin] using
      card_edgeFinset_le_extremalNumber paddedHost_free
  exact (by norm_num : (7 : ℝ) / 2 ≤ 4).trans (by exact_mod_cast h₄)

example : paddedHost.edgeFinset.card < 7 := by rw [paddedHost_edges]; decide

private theorem sampleOrder_ge (j : ℕ) (hj : 1 ≤ j) : j + 2 ≤ sampleOrder j := by
  simp only [sampleOrder, ite_eq_right (by omega : j ≠ 0)]
  split <;> omega

-- The initial sample has no edges available, so the sampled bound at γ = 1 is only eventual.
example : extremalNumber (sampleOrder 0) (⊤ : SimpleGraph (Fin 3)) = 0 := by
  rw [extremalNumber_top, Fintype.card_fin]
  change turanNumber 1 2 = 0
  rw [turanNumber_two]
  decide

-- An end-to-end client with recurring dips. On the tail, Mantel's formula supplies the sampled
-- power bound at γ = 1.
example : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ (extremalNumber n (⊤ : SimpleGraph (Fin 3)) : ℝ) := by
  have ht : Tendsto sampleOrder atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨max b 1, fun j hj => ?_⟩
    have hge := sampleOrder_ge j ((le_max_right b 1).trans hj)
    exact (le_max_left b 1).trans (hj.trans (by omega))
  have hr : ∀ᶠ j in atTop, sampleOrder (j + 1) ≤ 2 * sampleOrder j := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    simp only [sampleOrder, ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j + 1 ≠ 0)]
    split <;> split <;> omega
  have hs : ∀ᶠ j in atTop, (sampleOrder j : ℝ) ^ (1 : ℝ) ≤
      (extremalNumber (sampleOrder j) (⊤ : SimpleGraph (Fin 3)) : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with j hj
    have h4 : 4 ≤ sampleOrder j := by have := sampleOrder_ge j (by omega); omega
    rw [Real.rpow_one, extremalNumber_top, Fintype.card_fin]
    change (sampleOrder j : ℝ) ≤ (turanNumber (sampleOrder j) 2 : ℝ)
    rw [turanNumber_two]
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      (by simpa [pow_two, mul_comm] using Nat.mul_le_mul_right (sampleOrder j) h4)
  simpa only [Real.rpow_neg_one, Real.rpow_one, div_eq_inv_mul] using
    extremalNumber_eventually_rpow_lower_of_sampled_orders (⊤ : SimpleGraph (Fin 3))
      (fun v => ⟨v + 1, by simp⟩) sampleOrder ht (by norm_num) hr hs

end MathlibExtTest.Combinatorics.SimpleGraph.ExtremalSampledOrders
