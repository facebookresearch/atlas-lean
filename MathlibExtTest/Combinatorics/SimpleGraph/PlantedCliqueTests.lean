/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.PlantedClique
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the planted clique model

On three vertices, fixing edge `01` leaves four equiprobable outputs, each with two of the
original eight graphs as preimages. On two vertices, planting the full set replaces a fair
coin by the complete graph. A singleton prior pins the exact search target without adding any
edges.
-/

open SimpleGraph
open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

private def plantedPair : Finset (Fin 3) := {0, 1}

private def outside (b c : Bool) : SimpleGraph (Fin 3) :=
  (if b then edge 0 2 else ⊥) ⊔ (if c then edge 1 2 else ⊥)

private lemma outside_not_adj_01 (b c : Bool) : ¬ (outside b c).Adj 0 1 := by
  cases b <;> cases c <;> simp [outside, sup_adj, edge_adj]

private lemma config_fiber (b c : Bool) :
    {G : SimpleGraph (Fin 3) | ∀ i j, (outside b c ⊔ edge 0 1).Adj i j ↔
        G.Adj i j ∨ (i ∈ plantedPair ∧ j ∈ plantedPair ∧ i ≠ j)} =
      {outside b c, outside b c ⊔ edge 0 1} := by
  have hc (i j : Fin 3) : (edge 0 1 : SimpleGraph (Fin 3)).Adj i j ↔
      i ∈ plantedPair ∧ j ∈ plantedPair ∧ i ≠ j := by
    fin_cases i <;> fin_cases j <;> simp [edge_adj, plantedPair]
  ext G
  simp only [Set.mem_ofPred_eq, ← hc, ← sup_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hAdj
    simp only [sup_adj] at hAdj
    by_cases he : G.Adj 0 1
    · right
      ext i j
      rw [sup_adj, hAdj i j]
      exact (or_iff_left_of_imp fun ha => ((edge_le_iff (G := G)).2 (Or.inr he)) ha).symm
    · left
      have hNot (i j : Fin 3) (hEdge : (edge 0 1 : SimpleGraph (Fin 3)).Adj i j) :
          ¬ G.Adj i j ∧ ¬ (outside b c).Adj i j := by
        rw [edge_adj] at hEdge
        rcases hEdge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he, outside_not_adj_01 b c⟩
        · rw [G.adj_comm 1 0, (outside b c).adj_comm 1 0]
          exact ⟨he, outside_not_adj_01 b c⟩
      ext i j
      by_cases hij : (edge 0 1 : SimpleGraph (Fin 3)).Adj i j
      · simp [(hNot i j hij).1, (hNot i j hij).2]
      · simpa [hij] using (hAdj i j).symm
  · rintro (rfl | rfl) <;> simp

-- Each outcome has probability 2/8, not 1/8 (two preimages) or 1/2 (two independent coins).
example (b c : Bool) :
    (plantedCliqueModel 3 (by decide)).conditionalLaw plantedPair (outside b c ⊔ edge 0 1)
      = 1 / 4 := by
  have hn : outside b c ≠ outside b c ⊔ edge 0 1 := by
    intro h
    have hadj : (outside b c ⊔ edge 0 1).Adj 0 1 := (sup_adj ..).2 (.inr (by simp [edge_adj]))
    exact outside_not_adj_01 b c (h ▸ hadj)
  let fiber : Finset (SimpleGraph (Fin 3)) := {outside b c, outside b c ⊔ edge 0 1}
  have hFiber : (fiber : Set (SimpleGraph (Fin 3))) = {outside b c, outside b c ⊔ edge 0 1} := by
    simp [fiber]
  have hNotMem : outside b c ∉ ({outside b c ⊔ edge 0 1} : Finset (SimpleGraph (Fin 3))) :=
    Finset.mem_singleton.not.mpr hn
  rw [plantedCliqueModel_conditionalLaw_apply, config_fiber, ← hFiber,
    PMF.toOuterMeasure_apply_finset]
  simp only [fiber, Finset.sum_insert hNotMem, Finset.sum_singleton,
    plantedCliqueModel_nullLaw_apply, show (3 : ℕ).choose 2 = 3 by decide]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  have hquarter : ((1 / 4 : ℝ≥0) : ℝ≥0∞) = 1 / 4 := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  rw [← hhalf, ← hquarter]
  simp only [← ENNReal.coe_pow, ← ENNReal.coe_add, ENNReal.coe_inj]
  apply Subtype.ext
  norm_num

-- No edges are forced when the planted set is empty.
example : (plantedCliqueModel 2 (by decide)).conditionalLaw ∅ ⊥ = 1 / 2 := by
  rw [plantedCliqueModel_conditionalLaw_apply]
  have h : {G : SimpleGraph (Fin 2) | ∀ i j, (⊥ : SimpleGraph (Fin 2)).Adj i j ↔
      G.Adj i j ∨ (i ∈ (∅ : Finset (Fin 2)) ∧ j ∈ (∅ : Finset (Fin 2)) ∧ i ≠ j)} = {⊥} := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.notMem_empty, false_and, or_false, Set.mem_singleton_iff]
    exact ⟨fun hg => by ext i j; exact (hg i j).symm, fun hg => by subst G; simp⟩
  rw [h, PMF.toOuterMeasure_apply_singleton, plantedCliqueModel_nullLaw_apply,
    show (2 : ℕ).choose 2 = 1 by decide, pow_one]

private lemma full_mass (G : SimpleGraph (Fin 2)) :
    (plantedCliqueModel 2 (by decide)).conditionalLaw Finset.univ G =
      if G = ⊤ then 1 else 0 := by
  rw [plantedCliqueModel_conditionalLaw_apply]
  have h (H : SimpleGraph (Fin 2)) (i j : Fin 2) :
      H.Adj i j ∨ (i ∈ (Finset.univ : Finset (Fin 2)) ∧ j ∈ (Finset.univ : Finset (Fin 2)) ∧
        i ≠ j) ↔ (⊤ : SimpleGraph (Fin 2)).Adj i j := by
    simp only [Finset.mem_univ, true_and, top_adj]
    exact or_iff_right_of_imp Adj.ne
  have he : (∀ i j, G.Adj i j ↔ (⊤ : SimpleGraph (Fin 2)).Adj i j) ↔ G = ⊤ :=
    ⟨fun hg => by ext i j; exact hg i j, fun hg => by subst G; simp⟩
  simp_rw [h, he]
  by_cases hG : G = ⊤
  · simp only [hG, Set.ofPred_true, ite_true]
    exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  · simp [hG]

example : (plantedCliqueModel 2 (by decide)).conditionalLaw Finset.univ ⊤ = 1 := by
  simpa using full_mass ⊤

example : (plantedCliqueModel 2 (by decide)).conditionalLaw Finset.univ ⊥ = 0 := by
  have h : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ := by
    intro h
    have ha : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
    simp [← h] at ha
  simpa [h] using full_mass ⊥

-- Edges 01 and 02 but not 12: both signs outside the mask are nonzero.
private def mixed : SimpleGraph (Fin 3) := edge 0 1 ⊔ edge 0 2

example : (plantedCliqueModel 3 (by decide)).signedAdj mixed 0 1 = 1 := by
  simp [plantedCliqueModel_signedAdj_apply, mixed, sup_adj, edge_adj]

example : (plantedCliqueModel 3 (by decide)).signedAdj mixed 2 2 = 0 := by
  simp [plantedCliqueModel_signedAdj_apply]

example : (plantedCliqueModel 3 (by decide)).noise plantedPair mixed 0 1 = 0 := by
  simp [plantedCliqueModel_noise_apply, plantedPair]

example : (plantedCliqueModel 3 (by decide)).noise plantedPair mixed 0 2 = 1 := by
  simp [plantedCliqueModel_noise_apply, plantedPair, mixed, sup_adj, edge_adj]

example : (plantedCliqueModel 3 (by decide)).noise plantedPair mixed 2 0 = 1 := by
  simp [plantedCliqueModel_noise_apply, plantedPair, mixed, sup_adj, edge_adj]

example : (plantedCliqueModel 3 (by decide)).noise plantedPair mixed 1 2 = -1 := by
  simp [plantedCliqueModel_noise_apply, plantedPair, mixed, sup_adj, edge_adj]

example : (plantedCliqueModel 3 (by decide)).noise plantedPair mixed 2 2 = 0 := by
  simp [plantedCliqueModel_noise_apply, plantedPair]

-- With the full set on two vertices, W is zero and the norm bound is sharp: M - vvᵀ is -I.
example :
    let v : Fin 2 → ℝ := fun _ => 1
    ‖(plantedCliqueModel 2 (by decide)).signedAdj ⊤ - Matrix.vecMulVec v v‖ = 1 := by
  dsimp only
  have h : (plantedCliqueModel 2 (by decide)).signedAdj ⊤ -
      Matrix.vecMulVec (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ)) =
        -Matrix.diagonal (fun _ => 1) := by
    ext i j
    rw [Matrix.sub_apply, plantedCliqueModel_signedAdj_apply, Matrix.vecMulVec_apply,
      Matrix.neg_apply]
    by_cases hij : i = j <;> simp [hij, top_adj]
  rw [h, norm_neg, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  · change 1 ≤ ‖(1 : Fin 2 → ℝ)‖
    simp

example : (plantedCliqueModel 2 (by decide)).noise Finset.univ ⊤ = 0 := by
  ext i j
  simp [plantedCliqueModel_noise_apply]

-- Client example: the conditional support gives the hypothesis of the matrix decomposition.
example {G : SimpleGraph (Fin 3)}
    (h : G ∈ ((plantedCliqueModel 3 (by decide)).conditionalLaw plantedPair).support) :
    let v := (plantedPair : Set (Fin 3)).indicator fun _ => (1 : ℝ)
    (plantedCliqueModel 3 (by decide)).signedAdj G =
      Matrix.vecMulVec v v - Matrix.diagonal v +
        (plantedCliqueModel 3 (by decide)).noise plantedPair G :=
  (plantedCliqueModel 3 (by decide)).signedAdj_decomposition plantedPair G
    (isNClique_of_mem_plantedCliqueModel_support _ h)

private def fixedTarget : {S : Finset (Fin 2) // S.card = 1} := ⟨{0}, by simp⟩

-- Against any prior (not just a point mass), always guessing {0} wins exactly its prior mass.
example (prior : PMF {S : Finset (Fin 2) // S.card = 1}) :
    (plantedCliqueModel 2 (by decide)).searchSuccess prior (fun _ => PMF.pure {0}) =
      prior fixedTarget := by
  rw [plantedCliqueModel_searchSuccess_eq, tsum_eq_single fixedTarget]
  · simp [fixedTarget, PMF.bind_const]
  · intro S hS
    have h : S.1 ≠ ({0} : Finset (Fin 2)) := fun h => hS (Subtype.ext h)
    simp [PMF.bind_const, PMF.pure_apply, h]

private lemma search_constant (T : Finset (Fin 2)) :
    (plantedCliqueModel 2 (by decide)).searchSuccess (PMF.pure fixedTarget) (fun _ => PMF.pure T) =
      if fixedTarget.1 = T then 1 else 0 := by
  rw [plantedCliqueModel_searchSuccess_eq, tsum_eq_single fixedTarget]
  · simp [PMF.bind_const, PMF.pure_apply]
  · intro S hS
    simp [PMF.pure_apply, hS]

example : (plantedCliqueModel 2 (by decide)).searchSuccess (PMF.pure fixedTarget)
    (fun _ => PMF.pure {0}) = 1 := by
  simpa [fixedTarget] using search_constant {0}

-- A different singleton is also a clique, but does not count as a successful recovery.
example : (plantedCliqueModel 2 (by decide)).searchSuccess (PMF.pure fixedTarget)
    (fun _ => PMF.pure {1}) = 0 := by
  have h : fixedTarget.1 ≠ {1} := by decide
  simpa [h] using search_constant {1}

private def full : {S : Finset (Fin 2) // S.card = 2} := ⟨Finset.univ, by decide⟩

-- The complete-graph test accepts the alternative surely but has a false positive half the time.
-- In particular the two error coordinates cannot be interchanged.
example : (plantedCliqueModel 2 (by decide)).detectionErrors (PMF.pure full)
    (fun G => PMF.pure (decide (G = ⊤))) = (1 / 2, 0) := by
  rw [plantedCliqueModel_detectionErrors_eq]
  have hAlt (G : SimpleGraph (Fin 2)) :
      (plantedCliqueModel 2 (by decide)).alternativeLaw (PMF.pure full) G =
        if G = ⊤ then 1 else 0 := by
    rw [plantedCliqueModel_alternativeLaw_apply, tsum_eq_single full]
    · simpa [full] using full_mass G
    · intro S hS
      simp [PMF.pure_apply, hS]
  congr 1
  · rw [tsum_eq_single ⊤]
    · simp [PMF.pure_apply, plantedCliqueModel_nullLaw_apply]
    · intro G hG
      simp [hG, PMF.pure_apply]
  · simp only [tsum_eq_zero_iff]
    intro G
    by_cases hG : G = ⊤ <;> simp [hAlt, hG, PMF.pure_apply]

-- A test that never reports "planted" misses every alternative graph.
example : (plantedCliqueModel 2 (by decide)).detectionErrors (PMF.pure full)
    (fun _ => PMF.pure false) = (0, 1) := by
  rw [plantedCliqueModel_detectionErrors_eq]
  simp only [PMF.pure_apply, Bool.true_eq_false, ite_false, ite_true, mul_zero, mul_one,
    tsum_zero, PMF.tsum_coe]
