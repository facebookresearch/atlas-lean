/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherriesComplete
import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCoincidence

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.RankedTreeCherriesComplete

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
open WantedExt.Biology.RankedTreeCherriesWanted

/-- Positive test for `shapeProbability` at `m = 2` (3 leaves): any ranked history on 3 leaves
has 1 cherry, so its shape has probability `2 ^ (2 - 1) / 2! = 1`. -/
example (h : RankedHistory 3) :
    ((randomJoining 3) {g : RankedHistory 3 | g.rankedTreeShape = h.rankedTreeShape}).toReal =
      (2 : ℝ) ^ (2 - h.rankedTreeShape.cherries) / (2 : ℕ).factorial :=
  shapeProbability 2 h.rankedTreeShape

/-- Positive test for `weightedSeries_closedForm`: extracting the coefficient of `z ^ 2`
yields a nontrivial identity in `Polynomial ℚ`. -/
example :
    let u : Polynomial ℚ := Polynomial.X
    let x := 1 - u ^ 2
    let E := PowerSeries.rescale (2 * u) (PowerSeries.exp (Polynomial ℚ))
    let F := PowerSeries.map (Polynomial.compRingHom x) series
    PowerSeries.coeff 2 (F * (PowerSeries.C (u - 1) * E + PowerSeries.C (1 + u))) =
      PowerSeries.coeff 2 (PowerSeries.X * PowerSeries.C x * (E - 1)) := by
  exact congrArg (PowerSeries.coeff 2) weightedSeries_closedForm

/-- Positive test for `mean_cherries` at `n = 3` and `n = 4`. -/
example :
    (∑ h : RankedHistory 3, (h.cherries : ℚ)) / Fintype.card (RankedHistory 3) = 1 ∧
    (∑ h : RankedHistory 4, (h.cherries : ℚ)) / Fintype.card (RankedHistory 4) = 4 / 3 := by
  constructor
  · rw [mean_cherries 3 (by omega)]; norm_num
  · rw [mean_cherries 4 (by omega)]; norm_num

/-- Positive test for `variance_cherries` at `n = 7`, giving `14 / 45`. -/
example :
    (∑ h : RankedHistory 7, ((h.cherries : ℚ) - (7 : ℚ) / 3) ^ 2) /
      (Fintype.card (RankedHistory 7) : ℚ) = (14 : ℚ) / 45 := by
  have h := variance_cherries 7 (by omega)
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- Positive test for `coincidence_eq_eval` at `n = 4`: since `coincidence 4 = 5 / 9`,
`G_4(1 / 2) = 5 / 12`. -/
example : (pgf 4).eval (1 / 2) = 5 / 12 := by
  have h := coincidence_eq_eval 4 (by omega)
  rw [coincidence_four] at h
  norm_num at h
  linarith

/-- Negative boundary test for `mean_cherries`: the hypothesis `2 < n` is sharp — at `n = 2`
there is a unique ranked history and it has 1 cherry, so the mean is `1 ≠ 2 / 3`. -/
example :
    (∑ h : RankedHistory 2, (h.cherries : ℚ)) / Fintype.card (RankedHistory 2) ≠
      (2 : ℚ) / 3 := by
  have hcard : Fintype.card (RankedHistory 2) = 1 := by
    rw [card_rankedHistory]; decide
  have hall : ∀ h : RankedHistory 2, h.cherries = 1 := by
    intro h
    have h1 : ({Finset.univ} : Finset (Finset (Fin 2))) = (partitionsOf h).getD 1 ∅ :=
      (partitionsOf_getD_pred h (by omega)).symm
    have hmem : (Finset.univ : Finset (Fin 2)) ∈ blocksOfCard 2 (partitionsOf h) := by
      simp only [blocksOfCard, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, id_eq]
      refine ⟨⟨(partitionsOf h).getD 1 ∅, ?_, h1 ▸ Finset.mem_singleton_self _⟩, by simp⟩
      rw [List.getD_eq_getElem _ ∅ (by rw [length_partitionsOf]; omega)]
      exact List.getElem_mem _
    have hpos : 1 ≤ h.cherries := Finset.card_pos.2 ⟨Finset.univ, hmem⟩
    have hle : h.cherries ≤ 1 := by
      have hsub : blocksOfCard 2 (partitionsOf h) ⊆ {Finset.univ} := by
        intro B hB
        simp only [blocksOfCard, Finset.mem_filter] at hB
        rw [Finset.mem_singleton]
        exact Finset.eq_univ_of_card B (by simpa using hB.2)
      calc h.cherries = (blocksOfCard 2 (partitionsOf h)).card := rfl
        _ ≤ ({Finset.univ} : Finset (Finset (Fin 2))).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    omega
  have hsum : (∑ h : RankedHistory 2, (h.cherries : ℚ)) = 1 := by
    have : (∑ h : RankedHistory 2, (h.cherries : ℚ)) = ∑ _h : RankedHistory 2, (1 : ℚ) :=
      Finset.sum_congr rfl fun h _ => by rw [hall h, Nat.cast_one]
    rw [this, Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  rw [hsum, hcard]
  norm_num

end DomainsTest.Biology.PopulationGenetics.Coalescent.RankedTreeCherriesComplete
