/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.ComputerScience.DefectiveColouring
import Mathlib.Tactic.Convert

/-!
# Tests for defective colourings

Apply the existence theorem to the complete graph on four vertices, with zero and positive
defect, and to the empty vertex type. The zero-defect colouring is injective.

Sources: L. Lovász, "On decomposition of graphs", Studia Scientiarum Mathematicarum
Hungarica 1 (1966); F. Kuhn, "Weak Graph Colorings: Distributed Algorithms and Applications",
SPAA 2009.
-/

namespace MathlibExtTest.ComputerScience.DefectiveColouring

example : ∃ c : Fin 4 → Fin 4, Function.Injective c := by
  classical
  have hdegree : @SimpleGraph.maxDegree (Fin 4) ⊤ _ (Classical.decRel _) = 3 := by
    calc
      _ = (⊤ : SimpleGraph (Fin 4)).maxDegree := by congr
      _ = 3 := by simp
  have h := SimpleGraph.exists_defectiveColoring (Fin 4) ⊤ 0
  rw [hdegree] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun u v huv => ?_⟩
  by_contra hne
  have hv := hc v
  simp only [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hv
  exact hv (fun hvu => hne hvu.symm) huv

example : ∃ c : Fin 4 → Fin 2, ∀ v : Fin 4,
    (((⊤ : SimpleGraph (Fin 4)).neighborFinset v).filter fun u => c u = c v).card ≤ 1 := by
  classical
  have hdegree : @SimpleGraph.maxDegree (Fin 4) ⊤ _ (Classical.decRel _) = 3 := by
    calc
      _ = (⊤ : SimpleGraph (Fin 4)).maxDegree := by congr
      _ = 3 := by simp
  have h := SimpleGraph.exists_defectiveColoring (Fin 4) ⊤ 1
  rw [hdegree] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun v => ?_⟩
  convert hc v using 1
  congr 2
  ext u
  simp [eq_comm]

example : ∃ c : Fin 0 → Fin 1, ∀ v : Fin 0,
    (((⊥ : SimpleGraph (Fin 0)).neighborFinset v).filter fun u => c u = c v).card ≤ 0 := by
  classical
  have hdegree : @SimpleGraph.maxDegree (Fin 0) ⊥ _ (Classical.decRel _) = 0 := by simp
  have h := SimpleGraph.exists_defectiveColoring (Fin 0) ⊥ 0
  rw [hdegree] at h
  obtain ⟨c, _⟩ := h
  exact ⟨c, fun v => Fin.elim0 v⟩

end MathlibExtTest.ComputerScience.DefectiveColouring
