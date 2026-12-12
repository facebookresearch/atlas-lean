/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DeCaenTuranDefectGrowth
import Mathlib.Tactic.NormNum

/-! Tests for the complete uniform hypergraph and its Turán density ratio. -/

namespace MathlibExt.Combinatorics.DeCaenTuranDefectGrowthWanted

open Finset

-- The full family of singletons gives the base cover, with an explicit edge in each pair.
example {n : ℕ} (a b : Fin n) :
    ∃ e ∈ completeHypergraphEdges 1 n, e ⊆ ({a, b} : Finset (Fin n)) := by
  refine ⟨{a}, mem_powersetCard.mpr ⟨subset_univ _, card_singleton _⟩, ?_⟩
  simp

private theorem one_uniform_one : turanNumber 1 1 = 1 := by
  classical
  let K := completeHypergraphEdges 1 1
  have hK : K.card = 1 := by simp [K, completeHypergraphEdges, card_powersetCard]
  unfold turanNumber
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun E hE =>
      (card_le_card (mem_powerset.mp (mem_filter.mp hE).1 : E ⊆ K)).trans hK.le
  · have hfree : ¬ ∃ f : Fin 2 ↪ Fin 1,
        ∀ e ∈ completeHypergraphEdges 1 2, map f e ∈ K := by
      rintro ⟨f, _⟩
      have h := Fintype.card_le_of_injective f f.injective
      simp at h
    calc
      1 = K.card := hK.symm
      _ ≤ _ := Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hfree⟩)

private theorem one_uniform_two : turanNumber 1 2 = 1 := by
  classical
  let K := completeHypergraphEdges 1 2
  have hK : K.card = 2 := by simp [K, completeHypergraphEdges, card_powersetCard]
  unfold turanNumber
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro E hE
    obtain ⟨hsub, hfree⟩ := mem_filter.mp hE
    have hEK : E ⊆ K := mem_powerset.mp hsub
    by_contra! h
    have heq : E = K := eq_of_subset_of_card_le hEK (by omega)
    apply hfree
    refine ⟨Function.Embedding.refl _, fun e he => ?_⟩
    simpa [heq, K] using he
  · let E : Finset (Finset (Fin 2)) := {{0}}
    have hE : E.card = 1 := card_singleton _
    have hle : E.card ≤ turanNumber 1 2 := by
      unfold turanNumber
      apply Finset.le_sup
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · simp [E, mem_powersetCard]
      · rintro ⟨f, hf⟩
        have hmap : K.map (Finset.mapEmbedding f).toEmbedding ⊆ E := by
          intro e he
          obtain ⟨e', he', rfl⟩ := mem_map.mp he
          exact hf e' he'
        have htwo : 2 ≤ 1 := calc
          2 = K.card := hK.symm
          _ = (K.map (Finset.mapEmbedding f).toEmbedding).card := (card_map _).symm
          _ ≤ E.card := card_le_card hmap
          _ = 1 := hE
        omega
    exact hE.symm.le.trans hle

-- Check zero denominator, the upper endpoint, and a genuinely nontrivial ratio.
example : turanDensityRatio 1 0 = 0 := by norm_num [turanDensityRatio]

example : turanDensityRatio 1 1 = 1 := by norm_num [turanDensityRatio, one_uniform_one]

example : turanDensityRatio 1 2 = (1 : ℝ) / 2 := by
  norm_num [turanDensityRatio, one_uniform_two]

example (k : ℕ) : turanDensityComplete k = Filter.limsup (turanDensityRatio k) Filter.atTop := rfl

example : ¬ Filter.Tendsto (fun k : ℕ => (k : ℝ) * (1 - turanDensityComplete k))
    Filter.atTop Filter.atTop := conjecture_refuted

end MathlibExt.Combinatorics.DeCaenTuranDefectGrowthWanted
