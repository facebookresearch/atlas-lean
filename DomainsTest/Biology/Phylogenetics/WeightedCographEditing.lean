/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.WeightedCographEditing.Characterization
import Domains.Biology.Phylogenetics.WeightedCographEditing.Greedy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
/-! # Regression checks for weighted insertion and deletion and induced path avoidance -/

open Finset SimpleGraph Domains.Biology.Phylogenetics.WeightedCographEditing
open scoped ENNReal

-- A graph containing a path as a subgraph can still be a cograph: the extra edges matter.
example : P4Free (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  obtain ⟨f⟩ := h
  have hadj : (⊤ : SimpleGraph (Fin 4)).Adj (f 0) (f 2) :=
    (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
  have hpath : ¬ (pathGraph 4).Adj 0 2 := by decide
  exact hpath (f.map_adj_iff.mp hadj)

example : ¬ P4Free (pathGraph 4) := by
  intro h
  exact h (.refl _)

private def oldPairs : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3)}
private def newPairs : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(0, 2)}
private def original : SimpleGraph (Fin 4) := fromEdgeSet oldPairs
private def correction : SimpleGraph (Fin 4) := fromEdgeSet newPairs

private theorem edges_fromEdgeSet {t : Finset (Sym2 (Fin 4))} (ht : ∀ e ∈ t, ¬ e.IsDiag) :
    edges (fromEdgeSet t) = t := by
  classical
  ext e
  unfold edges
  simp only [mem_edgeFinset, edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, ht e h⟩⟩

private theorem original_edges : edges original = oldPairs := by
  apply edges_fromEdgeSet
  decide

private theorem correction_edges : edges correction = newPairs := by
  apply edges_fromEdgeSet
  decide

private theorem insertedPair : inserted original correction = {s(0, 2)} := by
  classical
  unfold inserted
  rw [original_edges, correction_edges]
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [Finset.mem_sdiff]
    fin_cases a <;> fin_cases b <;> decide

private theorem removedPair : removed original correction = {s(2, 3)} := by
  classical
  unfold removed inserted
  rw [original_edges, correction_edges]
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [Finset.mem_sdiff]
    fin_cases a <;> fin_cases b <;> decide

private def distinctCost (e : Sym2 (Fin 4)) : ℝ≥0∞ :=
  if e = s(0, 2) then 5 else if e = s(2, 3) then 7 else 100

-- The two changed unordered pairs cost 5 and 7; unchanged pairs cost nothing.
example : cost distinctCost original correction = 12 := by
  rw [cost_eq_inserted_add_removed, insertedPair, removedPair, sum_singleton, sum_singleton]
  have hi : distinctCost s(0, 2) = 5 := by simp [distinctCost]
  have hd : distinctCost s(2, 3) = 7 := by
    have hne : s(2, 3) ≠ (s(0, 2) : Sym2 (Fin 4)) := by decide
    simp [distinctCost, hne]
  rw [hi, hd]
  norm_num

-- Making the inserted pair immutable gives infinite cost, not cost 7.
example : cost (fun e => if e = s(0, 2) then ⊤ else 7) original correction = ⊤ := by
  rw [cost_eq_inserted_add_removed, insertedPair, sum_singleton]
  simp

-- A duplication cuts existing crossing edges, whereas a speciation fills the other pairs.
example : crossCost distinctCost original .dup {0, 1} {2, 3} = 100 := by
  classical
  have hs : (oldPairs.filter (fun e => ∃ x ∈ ({0, 1} : Finset (Fin 4)),
      ∃ y ∈ ({2, 3} : Finset (Fin 4)), e = s(x, y))) = {s(1, 2)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [Finset.mem_filter]
      fin_cases a <;> fin_cases b <;> decide
  unfold crossCost
  dsimp only
  rw [original_edges]
  calc
    _ = ∑ e ∈ ({s(1, 2)} : Finset (Sym2 (Fin 4))), distinctCost e := by
      apply Finset.sum_congr
      · ext e
        have h := Finset.ext_iff.mp hs e
        simp only [Finset.mem_filter] at h ⊢
        exact h
      · intro _ _
        rfl
    _ = _ := by
      rw [sum_singleton]
      have h₁ : s(1, 2) ≠ (s(0, 2) : Sym2 (Fin 4)) := by decide
      have h₂ : s(1, 2) ≠ (s(2, 3) : Sym2 (Fin 4)) := by decide
      simp [distinctCost, h₁, h₂]

-- A speciation charges the missing pair across its split, not an existing edge.
example : crossCost distinctCost original .spec {0} {2} = 5 := by
  classical
  have he : s(0, 2) ∈ originalᶜ.edgeSet := by
    rw [SimpleGraph.mem_edgeSet]
    refine ⟨by decide, ?_⟩
    intro h
    have hmem : s(0, 2) ∈ edges original := by
      unfold edges
      simpa only [mem_edgeFinset, mem_edgeSet] using h
    rw [original_edges] at hmem
    exact (by decide : s(0, 2) ∉ oldPairs) hmem
  unfold crossCost
  dsimp only
  calc
    _ = ∑ e ∈ ({s(0, 2)} : Finset (Sym2 (Fin 4))), distinctCost e := by
      apply Finset.sum_congr
      · ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, x, rfl, y, rfl, hxy⟩
          exact hxy
        · rintro rfl
          exact ⟨by unfold edges; simpa only [mem_edgeFinset] using he,
            0, rfl, 2, rfl, rfl⟩
      · intro _ _
        rfl
    _ = _ := by simp [distinctCost]
