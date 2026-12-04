/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.CycleFactors

/-! # Clients of the cycle-factor expectation bound -/

open scoped BigOperators

private theorem top_outDegree {V : Type*} [Fintype V] (v : V) :
    (⊤ : Digraph V).outDegree v = Fintype.card V := by
  simp [Digraph.outDegree]

private theorem top_inDegree {V : Type*} [Fintype V] (v : V) :
    (⊤ : Digraph V).inDegree v = Fintype.card V := by
  simp [Digraph.inDegree]

-- The complete digraph on Bool is 2-regular, including its two loops.
private theorem expectedCycles_top_bool_le_eight : (⊤ : Digraph Bool).expectedCycles ≤ 8 := by
  simpa [Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)] using
    (⊤ : Digraph Bool).expectedCycles_le_eight (d := 2) le_rfl
      (by simp [top_outDegree]) (by simp [top_inDegree])

private theorem top_bool_cycleFactors_card_lower :
    (2 : ℝ) ^ 2 / Real.exp 2 ≤ ((⊤ : Digraph Bool).cycleFactors.card : ℝ) := by
  simpa using (⊤ : Digraph Bool).pow_div_exp_le_card_cycleFactors (d := 2) (by decide)
    (by simp [top_outDegree]) (by simp [top_inDegree])

private theorem top_bool_cycleFactors_nonempty : (⊤ : Digraph Bool).cycleFactors.Nonempty :=
  (⊤ : Digraph Bool).cycleFactors_nonempty (d := 2) (by decide)
    (by simp [top_outDegree]) (by simp [top_inDegree])

private theorem one_mem_cycleFactors_top_bool :
    (1 : Equiv.Perm Bool) ∈ (⊤ : Digraph Bool).cycleFactors :=
  Digraph.mem_cycleFactors.mpr (by simp)

private theorem cycleFactors_subset_top (G : Digraph Bool) [DecidableRel G.Adj] :
    G.cycleFactors ⊆ (⊤ : Digraph Bool).cycleFactors :=
  Digraph.cycleFactors_mono le_top

private theorem expectedCycles_bool_nonneg (G : Digraph Bool) [DecidableRel G.Adj] :
    0 ≤ G.expectedCycles :=
  G.expectedCycles_nonneg

-- The identity has two cycles and the transposition has one.
private theorem expectedCycles_top_two :
    (⊤ : Digraph (Fin 2)).expectedCycles = 3 / 2 := by
  rw [Digraph.expectedCycles_eq_sum_div_card, Digraph.cycleFactors_top]
  have hId : MetaMathlibExt.cycleQuotientCount (1 : Equiv.Perm (Fin 2)) = 2 := by
    simp [MetaMathlibExt.cycleQuotientCount_eq]
  have hSwap : MetaMathlibExt.cycleQuotientCount (Equiv.swap (0 : Fin 2) 1) = 1 := by
    rw [MetaMathlibExt.cycleQuotientCount_eq]
    have hType : (Equiv.swap (0 : Fin 2) 1).cycleType = {2} :=
      (Equiv.Perm.isCycle_swap (by decide)).cycleType
    have hFixed : Fintype.card (Function.fixedPoints (Equiv.swap (0 : Fin 2) 1)) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨v, hv⟩ => ?_⟩
      change Equiv.swap (0 : Fin 2) 1 v = v at hv
      fin_cases v <;> simp at hv
    simp [hType, hFixed]
  have hUniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  have hNe : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [hUniv, Finset.sum_pair hNe, Finset.card_pair hNe, hId, hSwap]
  norm_num

-- There are no cycle factors on a nonempty edgeless graph.
private theorem expectedCycles_bot : (⊥ : Digraph Bool).expectedCycles = 0 := by
  simp [Digraph.expectedCycles_eq_sum_div_card]

-- The loop on a single vertex meets both regularity hypotheses at degree one.
private theorem expectedCycles_degree_one_counterexample :
    let G : Digraph (Fin 1) := ⊤
    (∀ v, G.outDegree v = 1) ∧ (∀ v, G.inDegree v = 1) ∧
      ¬ G.expectedCycles ≤ 8 * ((Fintype.card (Fin 1) : ℝ) * Real.logb 2 1 / 1) := by
  dsimp only
  refine ⟨by simp [top_outDegree], by simp [top_inDegree], ?_⟩
  rw [Digraph.expectedCycles_eq_sum_div_card, Digraph.cycleFactors_top]
  have hUniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext σ
    simp [Subsingleton.elim σ 1]
  have hCount : MetaMathlibExt.cycleQuotientCount (1 : Equiv.Perm (Fin 1)) = 1 := by
    simp [MetaMathlibExt.cycleQuotientCount_eq]
  rw [hUniv]
  norm_num [hCount]
