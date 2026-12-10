/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.UniformDistributionMod
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

private theorem cast_period_three : recurrencePeriodMod (fun n => (n : ℤ)) 3 = 3 := by
  have hper : ∀ n : ℕ, ((n + 3 : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD 3] := by
    intro n
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    push_cast
    simp
  apply IsLeast.unique (recurrencePeriodMod_isLeast ⟨3, by decide, hper⟩)
  refine ⟨⟨by decide, hper⟩, ?_⟩
  intro k hk
  have hn := hk.2 0
  rw [zero_add, Nat.cast_zero, Int.modEq_zero_iff_dvd] at hn
  exact Nat.le_of_dvd hk.1 (by exact_mod_cast hn)

private theorem cast_count_three (x : ℤ) : residueCount (fun n => (n : ℤ)) 3 3 x = 1 := by
  rw [residueCount_eq_card_filter]
  have h : 0 ≤ x % 3 ∧ x % 3 < 3 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hfilter : ((Finset.range 3).filter fun n : ℕ => (n : ℤ) ≡ x [ZMOD 3]) =
      {(x % 3).toNat} := by
    apply Finset.ext
    intro n
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    change (n < 3 ∧ (n : ℤ) % 3 = x % 3) ↔ n = (x % 3).toNat
    have ht := Int.toNat_of_nonneg h.1
    omega
  simp [hfilter]

-- Starting at 4 with stride 2, the three residues are 1, 0, 2, with difference 2 modulo 3.
example : ∃ A B : ℤ, ¬ (3 : ℤ) ∣ B ∧
    ∀ i : ℕ, i < 3 → ((4 + i * 2 : ℕ) : ℤ) ≡ A + i * B [ZMOD 3] := by
  refine ⟨4, 2, by decide, fun i _ => ?_⟩
  push_cast
  exact Int.ModEq.refl _

example : ∃ A B : ℤ, ¬ (3 : ℤ) ∣ B ∧
    ∀ i : ℕ, i < 3 → ((4 + i * 2 : ℕ) : ℤ) ≡ A + i * B [ZMOD 3] := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hrec (n : ℕ) : ((n + 2 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) + (-1) * (n : ℤ) := by
    push_cast
    omega
  have hud : IsUniformlyDistributedMod (fun n => (n : ℤ)) 3 :=
    isUniformlyDistributedMod_iff.mpr (by simp [cast_period_three, cast_count_three])
  exact bumby_uniformlyDistributed_arithmeticProgression (p := 3) (c := 2)
    hrec (by decide) hud (by rw [cast_period_three]; decide) (by decide) 4

end MetaMathlibExt
