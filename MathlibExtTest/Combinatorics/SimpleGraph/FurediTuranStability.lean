/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FurediTuranStability
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

open SimpleGraph Finset
open scoped symmDiff

private lemma pentagon_free : (cycleGraph 5).CliqueFree 3 := by
  intro S h
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp h
  exact (by decide : ∀ a b c : Fin 5,
    ¬((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj a c ∧ (cycleGraph 5).Adj b c))
    a b c ⟨hab, hac, hbc⟩

private lemma pentagon_edges : (cycleGraph 5).edgeFinset.card = 5 := by decide +kernel

-- C₅ is one edge short of the triangle-free maximum six. Exactly one edge must be removed
-- to make it bipartite: the conclusion cannot be strengthened to zero deletions.
open Classical in
example : ∃ H ≤ cycleGraph 5, H.Colorable 2 ∧ H.edgeFinset.card = 4 := by
  classical
  obtain ⟨H, hle, hcol, hcount⟩ := pentagon_free.exists_colorable_subgraph_of_turan_deficit
    (t := 1) (by rw [pentagon_edges, turanNumber_two]; decide)
  have hne : H ≠ cycleGraph 5 := by
    rintro rfl
    have h := hcol.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)] at h
    exact (by decide : ¬(3 ≤ (2 : ℕ∞))) h
  have hlt := card_lt_card (edgeFinset_ssubset_edgeFinset.mpr (lt_of_le_of_ne hle hne))
  rw [pentagon_edges] at hcount hlt
  exact ⟨H, hle, hcol, by omega⟩

-- The same pentagon attains the edit-distance constant 3 as well: no two-class complete
-- multipartite graph, including a partition with an empty class, is closer than three edits.
private def distance (c : Fin 5 → Fin 2) : ℕ :=
  ((cycleGraph 5).edgeFinset ∆ ((⊤ : SimpleGraph (Fin 2)).comap c).edgeFinset).card

example : IsLeast (Set.range distance) 3 := by
  have lb : ∀ c : Fin 5 → Fin 2, 3 ≤ distance c := by decide +kernel
  obtain ⟨c, hc⟩ := pentagon_free.exists_multipartite_symmDiff_le (t := 1)
    (by rw [turanNumber_two, pentagon_edges]; decide)
  refine ⟨⟨c, (lb c).antisymm' ?_⟩, fun _ ⟨d, hd⟩ => hd ▸ lb d⟩
  unfold distance
  convert! hc using 1
  congr 1; ext p; simp [Finset.symmDiff_def]