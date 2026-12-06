/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MultichannelPartnerStrategies
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for partners in multichannel donation games

Two donation games with benefits `b = (4, 3/2)` and costs `c = (1, 1)`, the example of the
source's Supplementary Figs. 1–2. Game-wise Generous Tit-for-Tat, which cooperates after a
defection in game `k` with probability `1 - c k / b k`, is an unlinked partner, and unlinked AllC
is not. A linked strategy that fully forgives a defection in game `0` alone, above Generous
Tit-for-Tat's `3/4`, and punishes in game `1` instead, is a partner whatever its first move.

## References

* K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, "Evolving cooperation in multichannel
  games", Nature Communications 11 (2020), 3885, Supplementary Note 3.
-/

open Domains.Biology.Ecology.MultichannelGameDistribution
open Domains.Biology.Ecology.MultichannelPartnerStrategies

namespace DomainsTest.Biology.Ecology.MultichannelPartnerStrategies

private noncomputable abbrev bEx : Fin 2 → ℝ := ![4, 3 / 2]

private noncomputable abbrev cEx : Fin 2 → ℝ := ![1, 1]

private theorem cEx_pos : ∀ k, 0 < cEx k := by
  intro k
  fin_cases k <;> norm_num

private theorem cEx_lt : ∀ k, cEx k < bEx k := by
  intro k
  fin_cases k <;> norm_num

/- Game-wise Generous Tit-for-Tat: cooperate after `C`, and after `D` in game `k` with probability
`1 - c k / b k`, that is `3/4` and `1/3`. -/
private noncomputable def gtft : Fin 2 → Bool → ℝ := fun k x => if x then 1 else ![3 / 4, 1 / 3] k

private theorem gtft_mem : ∀ k x, gtft k x ∈ Set.Icc (0 : ℝ) 1 := by
  intro k x
  fin_cases k <;> cases x <;> norm_num [gtft]

private theorem gtft_isPartner (p₀ : Fin 2 → ℝ) (hp₀ : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1) :
    IsPartner bEx cEx
      (reactive (fun k a => gtft k (a k)) p₀ (fun k a => gtft_mem k (a k)) hp₀) := by
  have hsc : IsSelfCooperative (reactive (fun k a => gtft k (a k)) p₀
      (fun k a => gtft_mem k (a k)) hp₀) :=
    isSelfCooperative_of_generous (fun k => by simp [gtft]) (x := 1 / 3) (by norm_num)
      fun k a => by
        simp only [gtft]
        split_ifs <;> fin_cases k <;> norm_num
  refine (isPartner_unlinked_iff cEx_pos cEx_lt hsc).2 fun k => ?_
  fin_cases k <;> norm_num [gtft]

/- Unlinked AllC is self-cooperative but not a partner: the co-player gains by defecting. -/
private theorem allC_not_isPartner (p₀ : Fin 2 → ℝ) (hp₀ : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1) :
    ¬ IsPartner bEx cEx (reactive (fun (_ : Fin 2) (_ : Fin 2 → Bool) => (1 : ℝ)) p₀
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) hp₀) := by
  have hsc : IsSelfCooperative (reactive (fun (_ : Fin 2) (_ : Fin 2 → Bool) => (1 : ℝ)) p₀
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) hp₀) :=
    isSelfCooperative_of_generous (fun _ => rfl) (x := 1) one_pos fun _ _ => le_rfl
  rw [isPartner_reactive_iff cEx_pos cEx_lt hsc]
  intro h
  have := h fun _ => false
  norm_num [Fin.sum_univ_two] at this

/- A linked strategy that fully forgives a defection in game `0` alone and punishes in game `1`
instead. -/
private noncomputable def forgiving : Fin 2 → (Fin 2 → Bool) → ℝ := fun k a =>
  (if a 0 then (if a 1 then ![1, 1] else ![3 / 4, 1 / 10])
    else (if a 1 then ![1, 1 / 3] else ![1 / 2, 1 / 10])) k

private theorem forgiving_mem : ∀ k a, forgiving k a ∈ Set.Icc (0 : ℝ) 1 := by
  intro k a
  simp only [forgiving]
  split_ifs <;> fin_cases k <;> norm_num

private theorem forgiving_isPartner (p₀ : Fin 2 → ℝ) (hp₀ : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1) :
    IsPartner bEx cEx (reactive forgiving p₀ forgiving_mem hp₀) := by
  have hsc : IsSelfCooperative (reactive forgiving p₀ forgiving_mem hp₀) :=
    isSelfCooperative_of_generous (fun k => by fin_cases k <;> simp [forgiving])
      (x := 1 / 10) (by norm_num) fun k a => by
        simp only [forgiving]
        split_ifs <;> fin_cases k <;> norm_num
  refine (isPartner_reactive_iff cEx_pos cEx_lt hsc).2 fun a => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y, a = ![x, y] := ⟨a 0, a 1, by funext i; fin_cases i <;> rfl⟩
  cases x <;> cases y <;> norm_num [Fin.sum_univ_two, forgiving]

/- It forgives a defection in game `0` alone with probability `1`, above the bound `3/4` that
every unlinked partner obeys in game `0`, while it cooperates in game `1` after that profile only
with probability `1/3`. -/
private theorem forgiving_more_forgiving :
    1 - cEx 0 / bEx 0 < forgiving 0 ![false, true] ∧ forgiving 1 ![false, true] < 1 := by
  norm_num [forgiving]

end DomainsTest.Biology.Ecology.MultichannelPartnerStrategies
