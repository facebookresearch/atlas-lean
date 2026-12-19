/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.WinnowingFingerprintComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.ComputationalBiology.WinnowingFingerprintComplete`

Focused nonzero positive tests for all six public theorems of Schleimer, Wilkerson and Aiken
(2003), plus genuinely checked negative boundary tests showing that dropping key hypotheses
causes the stated formulas to fail.
-/

namespace DomainsTest.Biology.ComputationalBiology.WinnowingFingerprintComplete

open Filter Topology
open WantedExt.Biology.ComputationalBiology.WinnowingFingerprintWanted

/-- The canonical local algorithm `F n h = localSel S h` is local for any `S`. -/
private lemma isLocal_localSel {H : Type*} [LinearOrder H] {w : ℕ} (S : (Fin w → H) → Fin w) :
    IsLocal S (fun _ h => localSel S h) := by
  intro n h
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro x hx
  unfold localSel at hx
  obtain ⟨⟨i, hi_mem⟩, _, rfl⟩ := Finset.mem_image.mp hx
  have hi_lt := Finset.mem_range.mp hi_mem
  by_cases hi : i + w ≤ n
  · simp only [hi, ↓reduceDIte]
    have hs := (S (window w h i hi)).2
    exact Finset.mem_range.mpr (by omega)
  · simp only [hi, ↓reduceDIte]
    have hw0 : w = 0 := by omega
    subst hw0
    exact Fin.elim0 (S (window 0 h i (by omega)))

/-- Positive test for `exists_selected_of_shared_substring` (Lemma 1) on concrete documents
`u` and `v` sharing a length-4 substring with `k = 2, w = 2` (`t = 3 ≤ 4`). -/
example :
    ∃ j, j + 2 ≤ 4 ∧
      1 + j ∈ localSel (fun _ : Fin 2 → ℕ => (⟨0, by decide⟩ : Fin 2))
        (kgramHashes 2 List.sum [9, 1, 2, 3, 4, 8]) ∧
      2 + j ∈ localSel (fun _ : Fin 2 → ℕ => (⟨0, by decide⟩ : Fin 2))
        (kgramHashes 2 List.sum [7, 6, 1, 2, 3, 4]) := by
  exact exists_selected_of_shared_substring (H := ℕ) 2 2 (by decide) (by decide)
    List.sum (fun _ => ⟨0, by decide⟩) (fun _ h => localSel (fun _ => ⟨0, by decide⟩) h)
    (isLocal_localSel _) [9, 1, 2, 3, 4, 8] [7, 6, 1, 2, 3, 4] 1 2 4
    (by decide) (by decide) (by decide) (by decide)

/-- Positive nonzero test for `card_charged_perm` at `n = 3, w = 2, i = 1`:
`#{σ | Charged 2 σ 1} * 3 = 12` (so 4 of the 6 permutations charge window 1). -/
example :
    Nat.card {σ : Equiv.Perm (Fin 3) // Charged 2 (fun x => σ x) 1} * 3 = 12 := by
  simpa [Nat.factorial] using card_charged_perm 3 2 1 (by decide) (by decide) (by decide)

/-- Positive nonzero test for `sum_card_winnow_perm` at `n = 3, w = 2`:
`(∑ σ : Perm (Fin 3), #winnow 2 σ) * 3 = 30` (average `10 / 6 = 5 / 3`). -/
example :
    (∑ σ : Equiv.Perm (Fin 3), (winnow 2 fun x => σ x).card) * 3 = 30 := by
  simpa [Nat.factorial] using sum_card_winnow_perm 3 2 (by decide) (by decide)

/-- Positive nonzero test for `sum_card_winnow_injective` with `H = Fin 4, n = 3, w = 2`:
`#{injective h : Fin 3 → Fin 4} = 24 > 0`, and `(∑ #winnow 2 h) * 3 = 24 * 5 = 120`. -/
example :
    (∑ h ∈ Finset.univ.filter (fun h : Fin 3 → Fin 4 => Function.Injective h),
        (winnow 2 h).card) * 3 =
      (Finset.univ.filter fun h : Fin 3 → Fin 4 => Function.Injective h).card * 5 := by
  simpa using sum_card_winnow_injective (H := Fin 4) 3 2 (by decide) (by decide) (by decide)

/-- Positive test for `tendsto_density_winnow_perm` at `w = 2`:
the expected density tends to `2 / 3`. -/
example :
    Tendsto (fun n : ℕ =>
        ((∑ σ : Equiv.Perm (Fin n), (winnow 2 fun x => σ x).card : ℕ) : ℝ) /
        (n.factorial * n)) atTop (𝓝 (2 / (2 + 1 : ℝ))) := by
  simpa using tendsto_density_winnow_perm 2 (by decide)

/-- Positive test for `density_local_ge` (Theorem 1) with `H = Fin 2, w = 2, ε = 1 / 10`. -/
example :
    ∀ᶠ n : ℕ in atTop, (1.5 : ℝ) / (2 + 1) - 1 / 10 ≤
      ((∑ h : Fin n → Fin 2,
          (localSel (fun _ : Fin 2 → Fin 2 =>
            (⟨0, by decide⟩ : Fin 2)) h).card : ℕ) : ℝ) /
        ((Fintype.card (Fin 2) : ℝ) ^ n * n) := by
  simpa using density_local_ge (H := Fin 2) 2 (by decide)
    (fun _ => ⟨0, by decide⟩) (fun _ h => localSel (fun _ => ⟨0, by decide⟩) h)
    (isLocal_localSel _) (1 / 10) (by norm_num)

/-- Negative boundary test for `card_charged_perm` when `1 ≤ i` fails (`i = 0`, `n = 3, w = 2`):
all other hypotheses (`1 ≤ w`, `i + w ≤ n`) hold, yet window `0` is charged for every
permutation `σ`, so `LHS = 6 * 3 = 18 ≠ 12 = 2 * 3!`. -/
example :
    Nat.card {σ : Equiv.Perm (Fin 3) // Charged 2 (fun x => σ x) 0} * (2 + 1) ≠
      2 * (3 : ℕ).factorial := by
  have hall : ∀ σ : Equiv.Perm (Fin 3), Charged 2 (fun x => σ x) 0 := fun _ =>
    ⟨by decide, by decide, fun i' _ hlt => absurd hlt (Nat.not_lt_zero i')⟩
  have hcard : Nat.card {σ : Equiv.Perm (Fin 3) // Charged 2 (fun x => σ x) 0} = 6 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.subtypeUnivEquiv hall),
      Fintype.card_perm, Fintype.card_fin]
    decide
  rw [hcard]
  decide

/-- Negative boundary test for `sum_card_winnow_perm` when `w ≤ n` fails (`n = 1, w = 2`):
`1 ≤ w` holds, yet there are no windows (`winnow 2 σ = ∅`), so
`LHS = 0 ≠ 3 = 1! * ((2 + 1) + 2 * (1 - 2))`. -/
example :
    (∑ σ : Equiv.Perm (Fin 1), (winnow 2 fun x => σ x).card) * (2 + 1) ≠
      (1 : ℕ).factorial * ((2 + 1) + 2 * (1 - 2)) := by
  have hzero : ∀ σ : Equiv.Perm (Fin 1), (winnow 2 fun x => σ x).card = 0 := fun σ => by
    simp [winnow]
  simp [hzero]

end DomainsTest.Biology.ComputationalBiology.WinnowingFingerprintComplete
