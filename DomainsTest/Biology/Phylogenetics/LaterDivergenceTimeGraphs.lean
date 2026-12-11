/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.LaterDivergenceTimeGraphs

/-! # Tests of the later-divergence-time graph characterization -/

open Phylogenetics.LaterDivergence
open Cslib.Bioinformatics.Phylogenetics.Splits

-- The leaves at the ends of the three-vertex path form the ingroup, not an edge.
example : (⟨0, 2, 1⟩ : Triplet (Fin 3)) ∈ colorTriples (SimpleGraph.pathGraph 3) id := by
  refine ⟨0, 2, 1, rfl, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    simp [SimpleGraph.pathGraph_adj]

-- With one species, even the smallest nonempty edge set is forbidden.
example : ¬ IsLDT (SimpleGraph.pathGraph 2) (fun _ => ()) := by
  intro h
  exact ((isLDT_iff _ _).1 h).1 0 1 (by simp [SimpleGraph.pathGraph_adj]) rfl

-- Distinct colors do not remedy an induced four-vertex path.
example : ¬ IsLDT (SimpleGraph.pathGraph 4) id := by
  intro h
  exact ((isLDT_iff _ _).1 h).2.1 (.refl _)

-- An edgeless single-gene graph is realizable even with an unused species.
example : IsLDT (⊥ : SimpleGraph Unit) (fun _ => false) := by
  apply (isLDT_iff _ _).2
  refine ⟨fun _ _ h => h.elim, ?_, ?_⟩
  · rintro ⟨e⟩
    have h := (@e.map_rel_iff 0 1).2 (by simp [SimpleGraph.pathGraph_adj])
    exact h.elim
  · refine ⟨_, isHierarchy_completion (Finset.univ_nonempty : (Finset.univ : Finset Bool).Nonempty)
        (F := ∅) (by simp) (by simp), ?_⟩
    rintro _ ⟨_, _, _, _, _, _, _, h, _⟩
    exact h.elim
