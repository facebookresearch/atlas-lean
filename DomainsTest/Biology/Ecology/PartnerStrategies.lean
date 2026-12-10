/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PartnerStrategies
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for a linked partner forgiving one game after defections in two

With two donation games, benefits `b = ![2, 3]` and costs `c = ![1, 1]`, so
`0 < c k < b k` holds strictly in both games and the unlinked bounds are
`1 - c 0 / b 0 = 1/2` and `1 - c 1 / b 1 = 2/3`, the witness of
`WantedExt.Biology.PartnerStrategiesWanted.linked_partner_forgiving_after_two_defections`
gives a profile with defections in two distinct games on which its own cooperation
probabilities satisfy the strict unlinked bounds, a partner for the all-cooperate and
the all-defect first moves, and full cooperation after full cooperation.
With three games, benefits `b = ![2, 3, 4]` and costs `c = ![1, 1, 1]`, the witness also
satisfies both strict bounds and is a partner for the all-cooperate first move.

## References

* K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, "Evolving cooperation in multichannel
  games", Nature Communications 11 (2020), 3885, Results, "Characterization of partners,
  semi-partners, and defectors", after Eqs. (4)–(5).
  https://doi.org/10.1038/s41467-020-17730-3
-/

open WantedExt.Biology.PartnerStrategiesWanted
open Domains.Biology.Ecology.MultichannelGameDistribution
open Domains.Biology.Ecology.MultichannelPartnerStrategies
open Matrix

namespace DomainsTest.Biology.Ecology.PartnerStrategies

private theorem hbc_two : ∀ k : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) k ∧
    (![1, 1] : Fin 2 → ℝ) k < (![2, 3] : Fin 2 → ℝ) k := by
  intro k
  fin_cases k <;> simp

private theorem allC_first_move_mem :
    ∀ k : Fin 2, (fun _ => (1 : ℝ)) k ∈ Set.Icc (0 : ℝ) 1 :=
  fun k => ⟨by norm_num, by norm_num⟩

private theorem allD_first_move_mem :
    ∀ k : Fin 2, (fun _ => (0 : ℝ)) k ∈ Set.Icc (0 : ℝ) 1 :=
  fun k => ⟨by norm_num, by norm_num⟩

/- The witness's own games satisfy the strict unlinked bounds. -/
private theorem strict_bounds_witness :
    ∃ (p : Fin 2 → (Fin 2 → Bool) → ℝ) (a : Fin 2 → Bool) (i j : Fin 2),
      i ≠ j ∧ a i = false ∧ a j = false ∧
      1 - (![1, 1] : Fin 2 → ℝ) i / (![2, 3] : Fin 2 → ℝ) i < p i a ∧
      p j a < 1 - (![1, 1] : Fin 2 → ℝ) j / (![2, 3] : Fin 2 → ℝ) j := by
  obtain ⟨p, hp, a, i, j, hP, hij, hai, haj, hlo, hhi⟩ :=
    linked_partner_forgiving_after_two_defections 2 le_rfl ![2, 3] ![1, 1] hbc_two
  exact ⟨p, a, i, j, hij, hai, haj, hlo, hhi⟩

/- The witness is a partner for the all-cooperate first move. -/
private theorem partner_allC_first_move :
    ∃ (p : Fin 2 → (Fin 2 → Bool) → ℝ) (hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1),
      IsPartner ![2, 3] ![1, 1] (reactive p (fun _ => 1) hp allC_first_move_mem) := by
  obtain ⟨p, hp, a, i, j, hP, -, -, -, -, -⟩ :=
    linked_partner_forgiving_after_two_defections 2 le_rfl ![2, 3] ![1, 1] hbc_two
  exact ⟨p, hp, hP _ _⟩

/- The witness is a partner for the all-defect first move. -/
private theorem partner_allD_first_move :
    ∃ (p : Fin 2 → (Fin 2 → Bool) → ℝ) (hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1),
      IsPartner ![2, 3] ![1, 1] (reactive p (fun _ => 0) hp allD_first_move_mem) := by
  obtain ⟨p, hp, a, i, j, hP, -, -, -, -, -⟩ :=
    linked_partner_forgiving_after_two_defections 2 le_rfl ![2, 3] ![1, 1] hbc_two
  exact ⟨p, hp, hP _ _⟩

/- The witness cooperates in every game after full cooperation. -/
private theorem coop_after_allC_witness :
    ∃ (p : Fin 2 → (Fin 2 → Bool) → ℝ) (_ : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1),
      ∀ k, p k (fun _ => true) = 1 := by
  obtain ⟨p, hp, a, i, j, hP, -, -, -, -, -⟩ :=
    linked_partner_forgiving_after_two_defections 2 le_rfl ![2, 3] ![1, 1] hbc_two
  exact ⟨p, hp, fun k => coop_allC_of_isSelfCooperative (hP _ allC_first_move_mem).2 k⟩

private theorem hbc_three : ∀ k : Fin 3, (0 : ℝ) < (![1, 1, 1] : Fin 3 → ℝ) k ∧
    (![1, 1, 1] : Fin 3 → ℝ) k < (![2, 3, 4] : Fin 3 → ℝ) k := by
  intro k
  fin_cases k <;> simp

private theorem three_game_partner_strict_bounds :
    ∃ (p : Fin 3 → (Fin 3 → Bool) → ℝ) (hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1)
      (a : Fin 3 → Bool) (i j : Fin 3),
      IsPartner ![2, 3, 4] ![1, 1, 1]
        (reactive p (fun _ => 1) hp (fun _ => Set.right_mem_Icc.mpr zero_le_one)) ∧
      i ≠ j ∧ a i = false ∧ a j = false ∧
      1 - (![1, 1, 1] : Fin 3 → ℝ) i / (![2, 3, 4] : Fin 3 → ℝ) i < p i a ∧
      p j a < 1 - (![1, 1, 1] : Fin 3 → ℝ) j / (![2, 3, 4] : Fin 3 → ℝ) j := by
  obtain ⟨p, hp, a, i, j, hP, hij, hai, haj, hlo, hhi⟩ :=
    linked_partner_forgiving_after_two_defections 3 (by decide) ![2, 3, 4] ![1, 1, 1] hbc_three
  exact ⟨p, hp, a, i, j, hP _ _, hij, hai, haj, hlo, hhi⟩

end DomainsTest.Biology.Ecology.PartnerStrategies
