/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.RectilinearSteinerGrid

/-! Small configurations for grid membership and rectilinear tree costs. -/

namespace RectilinearSteiner.Test

open Finset SimpleGraph

private abbrev Point := Fin 2 → ℝ
private def a : Point := ![0, 0]
private def b : Point := ![2, 0]
private def c : Point := ![1, 1]
private def mid : Point := ![1, 0]
private noncomputable def terminals : Finset Point := {a, b, c}

-- The median uses the first coordinate of c and the second coordinate of a.
private theorem median_candidate : {mid} ∈ candidates terminals := by
  classical
  apply mem_powerset.mpr
  apply singleton_subset_iff.mpr
  refine mem_sdiff.mpr ⟨mem_hananGrid.mpr ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨c, by simp [terminals], rfl⟩
    · exact ⟨a, by simp [terminals], rfl⟩
  · simp [terminals, mid, a, b, c, funext_iff, Fin.forall_fin_two]

-- An axis hyperplane alone does not suffice: 1/2 is not a terminal ordinate.
example : (![1, 1 / 2] : Point) ∉ hananGrid terminals := by
  intro h
  obtain ⟨p, hp, he⟩ := mem_hananGrid.mp h 1
  simp only [terminals, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [a, b, c] at he

-- Repetitions do not enlarge the discrete search space.
example : candidates ([a, b, a, c].toFinset) = candidates terminals := by
  classical
  congr 1
  ext p
  simp [terminals, or_left_comm]

private theorem card_terminals : terminals.card = 3 := by
  classical
  norm_num [terminals, a, b, c, funext_iff, Fin.forall_fin_two]

private theorem terminal_pair_cost {x y : terminals} (hxy : x ≠ y) :
    rectilinearWeight terminals s(x, y) = 2 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  simp only [terminals, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | norm_num [rectilinearWeight_mk, Fin.sum_univ_two, a, b, c]

-- Every terminal-only tree has exactly two edges, each of rectilinear length two.
private theorem terminal_triangle_mst : mstLength terminals (by simp [terminals]) = 4 := by
  classical
  obtain ⟨G, hG, hcost⟩ := mem_spanningCosts.mp
    (min'_mem _ (spanningCosts_nonempty (show terminals.Nonempty by simp [terminals])))
  change (spanningCosts terminals).min' _ = 4
  rw [← hcost, hG.edgeWeightSum_of_eq_const _ 2 (fun e he => ?_), Fintype.card_coe, card_terminals]
  · norm_num
  · induction e using Sym2.inductionOn with
    | _ x y => exact terminal_pair_cost (he : G.Adj x y).ne

private noncomputable def augmented : Finset Point := terminals ∪ {mid}
private noncomputable def center : augmented := ⟨mid, by simp [augmented]⟩

private theorem star_unit_edge (e : Sym2 augmented)
    (he : e ∈ (starGraph center).edgeSet) : rectilinearWeight augmented e = 1 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have spoke (v : augmented) (hv : v ≠ center) :
        rectilinearWeight augmented s(v, center) = 1 := by
      have hnot : v.val ≠ mid := fun h => hv (Subtype.ext h)
      have h := v.property
      simp only [augmented, terminals, mem_union, mem_insert, mem_singleton] at h
      rw [rectilinearWeight_mk]
      rcases h with (ha | hb | hc) | hm
      · norm_num [ha, center, mid, a, Fin.sum_univ_two]
      · norm_num [hb, center, mid, b, Fin.sum_univ_two]
      · norm_num [hc, center, mid, c, Fin.sum_univ_two]
      · exact (hnot hm).elim
    rcases starGraph_adj.mp (he : (starGraph center).Adj x y) with ⟨hne, rfl | rfl⟩
    · rw [Sym2.eq_swap]
      exact spoke y hne.symm
    · exact spoke x hne

private theorem median_star_cost :
    (starGraph center).edgeWeightSum (rectilinearWeight augmented) = 3 := by
  classical
  have hm := (mem_sdiff.mp (mem_powerset.mp median_candidate (mem_singleton_self mid))).2
  have hc : augmented.card = 4 := by simp [augmented, union_singleton, hm, card_terminals]
  rw [(isTree_starGraph center).edgeWeightSum_of_eq_const _ 1 star_unit_edge, Fintype.card_coe, hc]
  norm_num

-- A concrete tree makes the exhaustive search strictly better than the terminal-only MST.
private theorem median_improves : exhaustiveLength terminals (by simp [terminals]) <
    mstLength terminals (by simp [terminals]) := by
  have h := exhaustiveLength_le (by simp [terminals]) median_candidate
  have hc : (3 : ℝ) ∈ spanningCosts augmented :=
    mem_spanningCosts.mpr ⟨_, isTree_starGraph center, median_star_cost⟩
  rw [terminal_triangle_mst]
  exact (h.trans (min'_le _ _ hc)).trans_lt (by norm_num)

-- The Hanan grid of one point contains no optional Steiner point, even in dimension zero.
example {d : ℕ} (p : Fin d → ℝ) : candidates {p} = {∅} := by
  classical
  have hg : hananGrid {p} = {p} := by
    ext q
    simp only [mem_hananGrid, mem_singleton, exists_eq_left]
    exact ⟨fun h => (funext h).symm, fun h i => congrFun h.symm i⟩
  simp [candidates, hg]

-- A degree-two terminal is allowed: the star centered at a terminal contributes its actual cost.
example : ∃ r : terminals, (starGraph r).degree r = 2 ∧
    (starGraph r).edgeWeightSum (rectilinearWeight terminals) ∈ spanningCosts terminals := by
  let r : terminals := ⟨a, by simp [terminals]⟩
  exact ⟨r, by rw [degree_starGraph_center, Fintype.card_coe, card_terminals],
    mem_spanningCosts.mpr ⟨_, isTree_starGraph r, rfl⟩⟩

-- Three independent axis choices need not come from one terminal or from integral data.
example : (![-1, 2, 1 / 2] : Fin 3 → ℝ) ∈
    hananGrid {(![-1, 0, 0] : Fin 3 → ℝ), ![0, 2, 0], ![0, 0, 1 / 2]} := by
  apply mem_hananGrid.mpr
  intro i
  fin_cases i
  · exact ⟨![-1, 0, 0], by simp, rfl⟩
  · exact ⟨![0, 2, 0], by simp, rfl⟩
  · exact ⟨![0, 0, 1 / 2], by simp, rfl⟩

private theorem example_grid_card : (hananGrid terminals).card = 6 := by
  classical
  rw [hananGrid, Fintype.card_piFinset, Fin.prod_univ_two]
  norm_num [terminals, a, b, c]

private theorem example_optional_card : (hananGrid terminals \ terminals).card = 3 := by
  rw [card_sdiff_of_subset (subset_hananGrid _), example_grid_card, card_terminals]

-- Three optional points give 1, 3, 3, 1 subsets of sizes 0, 1, 2, 3.
-- Their complete distance tables contain 3 + 3*6 + 3*10 + 15 = 66 entries: fewer than
-- charging all eight subsets for the largest six-vertex complete graph (8*15 = 120).
private theorem example_distance_table :
    (distanceTable terminals (candidates terminals)).card = 66 := by
  rw [card_distanceTable, all_distanceRequests_by_size, example_optional_card, card_terminals]
  decide

example : (distanceTable terminals (candidates terminals)).card ≤ 120 := by
  have hsize (T : Finset Point) (hT : T ∈ candidates terminals) : (terminals ∪ T).card ≤ 6 := by
    rw [← example_grid_card]
    exact card_le_card (union_subset (subset_hananGrid _) ((mem_powerset.mp hT).trans sdiff_subset))
  have h := card_distanceRequests_le (S := terminals) (Subset.rfl) 6 hsize
  rw [example_optional_card] at h
  rwa [card_distanceTable]

example : ((distanceRequests terminals (candidates terminals)) ×ˢ (univ : Finset (Fin 2))).card =
    132 := by
  rw [card_product, ← card_distanceTable, example_distance_table]
  decide

-- A pruned search that tests only the empty subset still builds the terminal-only table.
example : (distanceTable terminals {∅}).card = 3 := by
  rw [card_distanceTable, card_distanceRequests]
  simp [card_terminals]

end RectilinearSteiner.Test
