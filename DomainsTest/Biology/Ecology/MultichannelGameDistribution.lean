/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MultichannelGameDistribution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for outcome distributions of multichannel games

For one channel the model is the iterated prisoner's dilemma of
`Domains.Biology.Ecology.IteratedGameMeanDistribution`: a one-channel reactive strategy is the
memory-one strategy `(p_C, p_D, p_C, p_D; p₀)`, and the round distributions agree. Errors perturb
the cooperation probabilities of a reactive strategy, and Akin's identity holds against any
co-player.

## References

* K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, "Evolving cooperation in multichannel
  games", Nature Communications 11 (2020), 3885, Supplementary Note 2.
-/

open Domains.Biology.Ecology Domains.Biology.Ecology.MultichannelGameDistribution

namespace DomainsTest.Biology.Ecology.MultichannelGameDistribution

private theorem mem01_one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

private theorem mem01_zero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

/- A one-channel reactive strategy is the memory-one strategy `(p_C, p_D, p_C, p_D; p₀)` of the
iterated prisoner's dilemma: the bridge between the two models. -/
private theorem reactive_one_eq_ofSingle_memoryOne {pC pD p₀ : ℝ} (hC : pC ∈ Set.Icc (0 : ℝ) 1)
    (hD : pD ∈ Set.Icc (0 : ℝ) 1) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) :
    reactive (fun _ a => if a 0 then pC else pD) (fun _ => p₀)
        (fun _ a => by split_ifs <;> assumption) (fun _ => h₀) =
      ofSingle (IteratedGameMeanDistribution.memoryOne ![pC, pD, pC, pD] p₀
        (IteratedGameMeanDistribution.isStrategy_vecCons hC hD hC hD) h₀) := by
  apply Strategy.ext
  funext t h a
  simp only [reactive_play, productProb, Fin.prod_univ_one, ofSingle]
  cases t with
  | zero => rfl
  | succ t =>
    simp only [reactiveCoop, IteratedGameMeanDistribution.memoryOne_coop_succ, other]
    obtain ⟨o, ho⟩ : ∃ o, h (Fin.last t) 0 = o := ⟨_, rfl⟩
    simp only [ho]
    fin_cases o <;> rfl

/- The bridge in action: one-channel AllC against AllD ends round `0` in `CD`, as in the iterated
prisoner's dilemma. -/
private theorem allC_allD_one_channel (ω : Fin 1 → Fin 4) :
    outcomeDist (ofSingle (IteratedGameMeanDistribution.memoryOne ![1, 1, 1, 1] 1
          (IteratedGameMeanDistribution.isStrategy_vecCons mem01_one mem01_one mem01_one
            mem01_one) mem01_one))
        (ofSingle (IteratedGameMeanDistribution.memoryOne ![0, 0, 0, 0] 0
          (IteratedGameMeanDistribution.isStrategy_vecCons mem01_zero mem01_zero mem01_zero
            mem01_zero) mem01_zero)) 0 ω =
      ![0, 1, 0, 0] (ω 0) := by
  rw [outcomeDist_ofSingle, IteratedGameMeanDistribution.outcomeDist_memoryOne_zero]
  generalize ω 0 = o
  fin_cases o <;> norm_num

/- With errors at rate `1/10`, two-channel AllC plays `CC` with probability `81/100`. -/
private theorem allC_withErrors_play (h : Fin 0 → Fin 2 → Fin 4) :
    (withErrors ⟨1 / 10, by norm_num, by norm_num⟩
      (reactive (fun _ _ => 1) (fun _ => 1) (fun _ _ => mem01_one) fun _ => mem01_one)).play 0 h
        (fun _ => true) = 81 / 100 := by
  rw [withErrors_reactive, reactive_play]
  simp [productProb_true, reactiveCoop, perturb]
  norm_num

/- Akin's identity: against any co-player, two-channel linked Tit-for-Tat, which cooperates in
both games exactly when the co-player cooperated in both, cooperates in game `0` in round `t + 1`
with the probability that the co-player cooperated in both games in round `t`. -/
private theorem linkedTitForTat_coop (τ : Strategy 2) (t : ℕ) :
    coopOne (reactive (fun _ a => if a = fun _ => true then 1 else 0) (fun _ => 1)
        (fun _ a => by split_ifs; exacts [mem01_one, mem01_zero])
        fun _ => mem01_one) τ (t + 1) 0 =
      ∑ ω, outcomeDist (reactive (fun _ a => if a = fun _ => true then 1 else 0) (fun _ => 1)
        (fun _ a => by split_ifs; exacts [mem01_one, mem01_zero])
        fun _ => mem01_one) τ t ω * (if other ω = fun _ => true then 1 else 0) :=
  coopOne_reactive_succ _ _ τ t 0

end DomainsTest.Biology.Ecology.MultichannelGameDistribution
