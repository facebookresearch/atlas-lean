/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.BoundedTreeDegreeLaw
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four labeled vertices distinguish uniform trees from uniform profiles

The six off-diagonal adjacency bits enumerate all simple graphs on the four labels. Selecting
three edges and no isolated vertices leaves twelve paths and four stars. We transport this
finite census to the *actual* tree type before summing its Gibbs weights. Counting each profile
just once would give a different normalizer and a different probability of the star profile.
-/

open Finset SimpleGraph MathlibExt.Probability.BoundedTreeDegree
open scoped Matrix ENNReal

namespace BoundedTreeDegreeFourTest

private abbrev Mask := Bool × Bool × Bool × Bool × Bool × Bool

private def table : Mask → Fin 4 → Fin 4 → Bool
  | (a, b, c, d, e, f) => ![![false, a, b, c], ![a, false, d, e],
      ![b, d, false, f], ![c, e, f, false]]

private def graph (m : Mask) : SimpleGraph (Fin 4) where
  Adj i j := table m i j = true
  symm := ⟨by
    rintro i j h
    rcases m with ⟨a, b, c, d, e, f⟩
    fin_cases i <;> fin_cases j <;> exact h⟩
  loopless := ⟨by
    intro i
    rcases m with ⟨a, b, c, d, e, f⟩
    fin_cases i <;> change ¬ false = true <;> decide⟩

private noncomputable def encode (G : SimpleGraph (Fin 4)) : Mask := by
  classical
  exact (decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 0 3),
    decide (G.Adj 1 2), decide (G.Adj 1 3), decide (G.Adj 2 3))

private theorem encode_graph (m : Mask) : encode (graph m) = m := by
  rcases m with ⟨a, b, c, d, e, f⟩
  simp [encode, graph, table]

private theorem graph_encode (G : SimpleGraph (Fin 4)) : graph (encode G) = G := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [graph, table, encode] <;>
    exact ⟨fun h => h.symm, fun h => h.symm⟩

private def deg (m : Mask) (i : Fin 4) : ℕ := (univ.filter fun j => table m i j = true).card

private theorem degree_graph (m : Mask) (i : Fin 4) [Fintype ((graph m).neighborSet i)] :
    (graph m).degree i = deg m i := by
  rename_i f
  let s := univ.filter fun j => table m i j = true
  let e : (graph m).neighborSet i ≃ ↥s :=
    { toFun := fun v => ⟨v.val, mem_filter.mpr ⟨mem_univ _,
          (mem_neighborSet (graph m) i v.val).mp v.property⟩⟩
      invFun := fun v => ⟨v.val, (mem_neighborSet (graph m) i v.val).mpr
          (mem_filter.mp v.property).2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  calc
    (graph m).degree i = @Fintype.card ((graph m).neighborSet i) f := by
      rw [card_neighborSet_eq_degree]
    _ = Fintype.card ↥s := Fintype.card_congr e
    _ = s.card := Fintype.card_coe s

private def Valid (m : Mask) : Prop := (∑ i, deg m i) = 6 ∧ ∀ i, 0 < deg m i
private instance (m : Mask) : Decidable (Valid m) := by unfold Valid; infer_instance
private abbrev Code := {m : Mask // Valid m}

-- Compute only Boolean adjacency and small natural counts. The following certificate gives
-- actual reachability: it supplies up to three edge steps from label zero, padded by stays.
private def Step (m : Mask) (i j : Fin 4) : Prop := i = j ∨ table m i j = true
private instance (m : Mask) (i j : Fin 4) : Decidable (Step m i j) := by
  unfold Step; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem small_walks : ∀ m : Code, ∀ v : Fin 4, ∃ a b : Fin 4,
    Step m.val 0 a ∧ Step m.val a b ∧ Step m.val b v := by decide

private theorem step_reachable {m : Mask} {i j : Fin 4} (h : Step m i j) :
    (graph m).Reachable i j := by
  rcases h with rfl | hij
  · rfl
  · exact (show (graph m).Adj i j from hij).reachable

private theorem valid_tree (m : Code) : (graph m.val).IsTree := by
  classical
  have walk (v : Fin 4) : (graph m.val).Reachable 0 v := by
    obtain ⟨a, b, h, k, l⟩ := small_walks m v
    exact (step_reachable h).trans ((step_reachable k).trans (step_reachable l))
  have handshake := (graph m.val).sum_degrees_eq_twice_card_edges
  simp only [degree_graph, m.property.1] at handshake
  have he : (graph m.val).edgeFinset.card = 3 := by omega
  apply isTree_iff_connected_and_card.mpr
  refine ⟨⟨fun u v => (walk u).symm.trans (walk v)⟩, ?_⟩
  simp only [Nat.card_eq_fintype_card, ← edgeFinset_card, he, Fintype.card_fin]

private theorem valid_of_tree (m : Mask) (h : (graph m).IsTree) : Valid m := by
  classical
  have he : (graph m).edgeFinset.card + 1 = 4 := by simpa using h.card_edgeFinset
  have hs := (graph m).sum_degrees_eq_twice_card_edges
  simp only [degree_graph] at hs
  refine ⟨by omega, fun i => ?_⟩
  rw [← degree_graph]
  exact lt_of_lt_of_le (h.connected.preconnected.minDegree_pos_of_nontrivial (G := graph m))
    ((graph m).minDegree_le_degree i)

private theorem degree_bound : ∀ m : Mask, ∀ v : Fin 4, deg m v ≤ 3 := by decide

private noncomputable def trees : Code ≃ Tree 4 3 where
  toFun m := ⟨graph m.val, valid_tree m, fun v => by
    rw [degree_graph]
    exact degree_bound m.val v⟩
  invFun T := ⟨encode T.val, valid_of_tree _ (by rw [graph_encode]; exact T.property.1)⟩
  left_inv m := Subtype.ext (encode_graph m.val)
  right_inv T := Subtype.ext (graph_encode T.val)

private def bins (m : Code) (i : Fin 3) : ℕ := (univ.filter fun v => deg m.val v = i.val + 1).card
private def pathBins : Fin 3 → ℕ := ![2, 2, 0]
private def starBins : Fin 3 → ℕ := ![3, 0, 1]

private theorem count_trees (m : Code) : degreeCount (trees m) = bins m := by
  classical
  have hd (v : Fin 4) : (trees m).val.degree v = deg m.val v := degree_graph _ _
  funext i
  unfold degreeCount bins
  apply congrArg Finset.card
  ext v
  simp only [mem_filter, mem_univ, true_and, hd]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem profiles : ∀ m : Code, ∀ i : Fin 3,
    bins m i = (if bins m 2 = 1 then starBins else pathBins) i := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem census : (univ.filter (fun m : Code => bins m 2 = 1)).card = 4 ∧
    (univ.filter (fun m : Code => ¬bins m 2 = 1)).card = 12 := by decide

-- This identity works for any profile observable, including real weights and PMF atoms.
open Classical in
private theorem sum_profiles {A : Type*} [AddCommMonoid A] (f : (Fin 3 → ℕ) → A) :
    ∑ T : Tree 4 3, f (degreeCount T) = 4 • f starBins + 12 • f pathBins := by
  calc
    _ = ∑ m : Code, f (degreeCount (trees m)) := (Equiv.sum_comp trees _).symm
    _ = ∑ m : Code, if bins m 2 = 1 then f starBins else f pathBins := by
      apply sum_congr rfl; intro m _
      have hp := funext (profiles m)
      by_cases h : bins m 2 = 1
      · simp only [ite_eq_left h] at hp ⊢
        exact congrArg f ((count_trees m).trans hp)
      · simp only [ite_eq_right h] at hp ⊢
        exact congrArg f ((count_trees m).trans hp)
    _ = (∑ _m ∈ univ.filter (fun m : Code => bins m 2 = 1), f starBins) +
        ∑ _m ∈ univ.filter (fun m : Code => ¬bins m 2 = 1), f pathBins := by
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl; intro m _
      by_cases h : bins m 2 = 1 <;> simp [h]
    _ = _ := by rw [sum_const, sum_const, census.1, census.2]

private def cost : Fin 3 → ℝ := ![0, 0, 1]

private theorem degree_energy (T : Tree 4 3) : energy cost T = degreeCount T 2 := by
  simp [energy, cost, Fin.sum_univ_three]

private theorem four_partition : partition 4 (Real.log 2) cost = 14 := by
  unfold partition
  simp_rw [degree_energy]
  rw [sum_profiles (fun m => Real.exp (-Real.log 2 * (m 2 : ℝ)))]
  norm_num [starBins, pathBins, nsmul_eq_mul, Real.exp_neg, Real.exp_log]

-- The atom is the full count profile (3,0,1), equivalently empirical frequencies (3/4,0,1/4).
-- There are four stars of weight 1/2 and twelve paths of weight 1, so its mass is 2/14, not 1/3.
example : partition 4 (Real.log 2) cost = 14 ∧
    (((gibbs (N := 4) (D := 3) (by decide) (by decide) (Real.log 2) cost).map
      (fun T => degreeCount T)) starBins).toReal = 1 / 7 := by
  classical
  refine ⟨four_partition, ?_⟩
  let atom (m : Fin 3 → ℕ) : ℝ≥0∞ := if starBins = m then
    ENNReal.ofReal (Real.exp (-Real.log 2 * (m 2 : ℝ)) / 14) else 0
  have evaluate : ((gibbs (N := 4) (D := 3) (by decide) (by decide) (Real.log 2) cost).map
      (fun T => degreeCount T)) starBins = ∑ T : Tree 4 3, atom (degreeCount T) := by
    rw [PMF.map_apply, tsum_fintype]
    apply sum_congr rfl; intro T _
    by_cases h : starBins = degreeCount T <;>
      simp [atom, h, gibbs, PMF.ofFintype_apply, degree_energy, four_partition]
  rw [evaluate, sum_profiles atom]
  have h : starBins ≠ pathBins := by
    intro heq
    have := congrFun heq 2
    norm_num [starBins, pathBins] at this
  simp only [atom, ite_eq_left rfl, ite_eq_right h, nsmul_zero, add_zero]
  norm_num [starBins, nsmul_eq_mul, ENNReal.toReal_mul, Real.exp_neg, Real.exp_log]

-- At zero energy the entropy is −log 2, but the degree-three coordinate adds log(2!)/2.
example (β : ℝ) : functional β (fun _ : Fin 3 => 0) ![1/2, 0, 1/2] = -Real.log 2 / 2 := by
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  calc
    _ = Real.log (1 / 2 : ℝ) + Real.log 2 / 2 := by
      norm_num [functional, Fin.sum_univ_three, Nat.factorial]
      ring
    _ = _ := by rw [hhalf]; ring

end BoundedTreeDegreeFourTest
