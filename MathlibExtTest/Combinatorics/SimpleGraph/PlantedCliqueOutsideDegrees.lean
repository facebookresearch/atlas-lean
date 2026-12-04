/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.PlantedCliqueOutsideDegrees
import Mathlib.Tactic.FinCases

/-! # Boundary cases for the planted-clique outside-degree event -/

open MeasureTheory
open scoped Classical ENNReal

namespace SimpleGraph

private def outsideDegreeEvent {n : ℕ} (S : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | ∃ v ∉ S, (5 / 8 : ℝ) * S.card < ((S.filter (G.Adj v)).card : ℝ)}

-- With every vertex planted, the exceptional event is empty, not just small.
private theorem fullPlant_probability :
    ((plantedCliqueModel 3).conditionalLaw Finset.univ).toMeasure.real
        (outsideDegreeEvent Finset.univ) = 0 := by
  have h : outsideDegreeEvent (Finset.univ : Finset (Fin 3)) = ∅ := by
    ext G
    simp [outsideDegreeEvent]
  rw [h, measureReal_empty]

-- Planting {0} adds no edge. Vertex 1 exceeds the threshold exactly on the fair edge {0, 1}.
private theorem singletonPlant_probability :
    ((plantedCliqueModel 2).conditionalLaw {0}).toMeasure.real
        (outsideDegreeEvent {0}) = 1 / 2 ∧
      ((plantedCliqueModel 2).conditionalLaw {0}).toMeasure.real
        (outsideDegreeEvent {0}) ≤ 2 * Real.exp (-(1 : ℝ) / 32) := by
  let S : Finset (Fin 2) := {0}
  refine ⟨?_, ?_⟩
  · change ((plantedCliqueModel 2).conditionalLaw S).toMeasure.real (outsideDegreeEvent S) = _
    have hEvent : outsideDegreeEvent S = {⊤} := by
      ext G
      simp only [outsideDegreeEvent, S, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, mul_one]
      constructor
      · rintro ⟨v, hv, hd⟩
        have hv' : v = 1 := by omega
        subst v
        have ha : G.Adj 1 0 := by
          by_contra hn
          norm_num [Finset.filter_singleton, hn] at hd
        exact eq_top_iff_forall_ne_adj.2 (by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [G.adj_symm ha])
      · rintro rfl
        refine ⟨1, by decide, ?_⟩
        norm_num [Finset.filter_singleton, top_adj]
    have hPlant : (⊤ : SimpleGraph (S : Set (Fin 2))).spanningCoe = ⊥ := by
      ext a b
      simp only [map_adj', bot_adj, iff_false]
      rintro ⟨hne, u, v, -, rfl, rfl⟩
      have hu : (u : Fin 2) = 0 := Finset.mem_singleton.mp u.property
      have hv : (v : Fin 2) = 0 := Finset.mem_singleton.mp v.property
      exact hne (hu.trans hv.symm)
    have hTop : MeasurableSet ({⊤} : Set (SimpleGraph (Fin 2))) := by
      have h : edgeSet ⁻¹' {edgeSet (⊤ : SimpleGraph (Fin 2))} = {⊤} := by
        ext G
        simp only [Set.mem_preimage, Set.mem_singleton_iff, edgeSet_injective.eq_iff]
      rw [← h]
      exact measurable_edgeSet (measurableSet_singleton _)
    rw [(plantedCliqueModel 2).conditionalLaw_eq_map, hPlant]
    simp only [sup_bot_eq]
    change (((plantedCliqueModel 2).nullLaw.map id).toMeasure.real (outsideDegreeEvent S)) = _
    rw [PMF.map_id, hEvent, measureReal_def, PMF.toMeasure_apply_singleton _ _ hTop,
      plantedCliqueModel_nullLaw_apply]
    simp
  · simpa [outsideDegreeEvent] using
      plantedCliqueModel_outsideDegree_tail ({0} : Finset (Fin 2)) (by simp)

end SimpleGraph
