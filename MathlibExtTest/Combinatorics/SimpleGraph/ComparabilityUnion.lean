/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.ComparabilityUnion
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Tests for unions of comparability graphs. -/

namespace SimpleGraph

private theorem completeGraph_isUnionOfComparabilityGraphs :
    (⊤ : SimpleGraph (Fin 2)).IsUnionOfComparabilityGraphs 1 := by
  apply isUnionOfComparabilityGraphs_iff_exists_partialOrders.mpr
  refine ⟨fun _ => inferInstance, fun x y => ?_⟩
  rw [top_adj]
  exact ⟨fun h => ⟨h, ⟨0, le_total x y⟩⟩, And.left⟩

private theorem emptyGraph_isUnionOfComparabilityGraphs_zero :
    (⊥ : SimpleGraph (Fin 2)).IsUnionOfComparabilityGraphs 0 := by
  simp

private theorem completeGraph_not_isUnionOfComparabilityGraphs_zero :
    ¬(⊤ : SimpleGraph (Fin 2)).IsUnionOfComparabilityGraphs 0 := by
  rw [isUnionOfComparabilityGraphs_zero]
  intro h
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  simp [h] at hadj

private theorem emptyGraph_sup_completeGraph_isUnionOfComparabilityGraphs :
    ((⊥ : SimpleGraph (Fin 2)) ⊔ ⊤).IsUnionOfComparabilityGraphs (2 + 3) :=
  (isUnionOfComparabilityGraphs_bot 2).sup
    (completeGraph_isUnionOfComparabilityGraphs.mono (by decide))

-- Transitivity forces consecutive edges of the induced cycle to alternate directions.
private theorem cycleGraph_five_not_isUnionOfComparabilityGraphs_one :
    ¬(cycleGraph 5).IsUnionOfComparabilityGraphs 1 := by
  intro h
  obtain ⟨P, hP⟩ := isUnionOfComparabilityGraphs_one.mp h
  let forward (i : Fin 5) := P.le i (i + 1)
  have hedge : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) := by decide
  have hchord : ∀ i : Fin 5, ¬(cycleGraph 5).Adj i ((i + 1) + 1) := by decide
  have hne : ∀ i : Fin 5, i ≠ (i + 1) + 1 := by decide
  rw [hP] at hedge hchord
  have alternate (i : Fin 5) : forward (i + 1) ↔ ¬forward i := by
    have hprev := (fromRel_adj _ _ _).mp (hedge i)
    have hnext := (fromRel_adj _ _ _).mp (hedge (i + 1))
    constructor
    · intro hnext' hprev'
      exact hchord i ((fromRel_adj _ _ _).mpr
        ⟨hne i, Or.inl (P.le_trans _ _ _ hprev' hnext')⟩)
    · intro hprev'
      rcases hnext.2 with hforward | hreverse
      · exact hforward
      · exact (hchord i ((fromRel_adj _ _ _).mpr
          ⟨hne i, Or.inr (P.le_trans _ _ _ hreverse (hprev.2.resolve_left hprev'))⟩)).elim
  have h0 : forward 1 ↔ ¬forward 0 := alternate 0
  have h1 : forward 2 ↔ ¬forward 1 := alternate 1
  have h2 : forward 3 ↔ ¬forward 2 := alternate 2
  have h3 : forward 4 ↔ ¬forward 3 := alternate 3
  have h4 : forward 0 ↔ ¬forward 4 := alternate 4
  tauto

-- Find an edge across unequal sets. The overlap case X = Y bounds independent sets.
private theorem exists_sparse_union_with_small_independent_sets :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n), G.IsUnionOfComparabilityGraphs 2 ∧
        (Nat.card G.edgeSet : ℝ) ≤ (n : ℝ) ^ (1 + (1 / 2 : ℝ)) ∧
        (∃ x y, G.Adj x y) ∧
        ∀ X : Finset (Fin n), G.IsIndepSet (X : Set (Fin n)) →
          (X.card : ℝ) < c * (n : ℝ) / (Real.log n) ^ 2 := by
  obtain ⟨c, hc, N, hN⟩ :=
    exists_sparse_union_of_comparability_graphs (1 / 2) (by norm_num) 2 (by decide)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlog.eventually_ge_atTop (c + 1))
  refine ⟨c, hc, max (max N M) 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  obtain ⟨G, hG, hcard, hcross⟩ := hN n (by omega)
  have hl := hM n (by omega)
  change c + 1 ≤ Real.log (n : ℝ) at hl
  have hlpos : 0 < Real.log n := by linarith
  have hsq : 2 * c ≤ (Real.log n) ^ 2 := by nlinarith [sq_nonneg (Real.log n - 1)]
  have hhalf : c * (n : ℝ) / (Real.log n) ^ 2 ≤ (n : ℝ) / 2 := by
    apply (div_le_div_iff₀ (pow_pos hlpos 2) (by norm_num)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) n)]
  let X := (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩
  have hXcard : X.card + 1 = n := by
    simpa [X] using Finset.card_erase_add_one
      (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
  have hX : c * (n : ℝ) / (Real.log n) ^ 2 ≤ (X.card : ℝ) := by
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hXcard' : (X.card : ℝ) + 1 = n := by exact_mod_cast hXcard
    linarith
  have huniv : c * (n : ℝ) / (Real.log n) ^ 2 ≤
      ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨x, _, y, _, hadj⟩ := hcross X Finset.univ hX huniv
  refine ⟨G, hG, hcard, ⟨x, y, hadj⟩, fun X hX => lt_of_not_ge fun hlarge => ?_⟩
  obtain ⟨x, hx, y, hy, hadj⟩ := hcross X X hlarge hlarge
  exact hX hx hy hadj.ne hadj

end SimpleGraph
