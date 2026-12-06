/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Basic
import MathlibExt.Combinatorics.Additive.ThreeTranslates

/-! # Tests for the three-translates sumset theorem -/

open scoped Pointwise

/-- Apply the theorem to the two-element set `{0, 1}` on both sides. Choose a prime
large enough for the density witness furnished by the theorem. -/
private theorem two_element_sumset :
    ∃ p : ℕ, p.Prime ∧ ∃ S : Finset (ZMod p),
      S ⊆ {0, 1} ∧ S.card ≤ 3 ∧ 3 ≤ (({0, 1} : Finset (ZMod p)) + S).card := by
  obtain ⟨α, hα, h⟩ := ZMod.exists_subset_card_le_three_with_large_sumset
  obtain ⟨m, hm⟩ := exists_nat_ge (2 / α)
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes m
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  let A : Finset (ZMod p) := {0, 1}
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  have hcard : A.card = 2 := by simp [A, zero_ne_one]
  have hdensity : (2 : ℝ) ≤ α * p := by
    have hp' : (m : ℝ) ≤ p := by exact_mod_cast hmp
    simpa only [mul_comm (p : ℝ) α] using (div_le_iff₀ hα).mp (hm.trans hp')
  obtain ⟨S, hsub, hsize, hsum⟩ := h p 2 hp A A hA hA hcard hcard hdensity
  exact ⟨p, hp, S, hsub, hsize, hsum⟩

/-- The unrestricted claim fails at prime modulus two. Both input sets have size two,
while even the whole ambient group has fewer than three elements. -/
private theorem no_unrestricted_two_element_sumset :
    let A : Finset (ZMod 2) := {0, 1}
    Nat.Prime 2 ∧ A.Nonempty ∧ A.card = 2 ∧
      ¬ (∃ S : Finset (ZMod 2), S ⊆ A ∧ S.card ≤ 3 ∧ 3 ≤ (A + S).card) := by
  dsimp only
  refine ⟨by decide, ⟨0, by simp⟩, by decide, ?_⟩
  rintro ⟨S, _, _, hsum⟩
  have hcard := Finset.card_le_univ (({0, 1} : Finset (ZMod 2)) + S)
  rw [ZMod.card 2] at hcard
  omega

/-- Three shifts of an explicit five-element set reach nine sums. -/
private theorem three_shifts_suffice :
    let A : Finset (ZMod 11) := {0, 1, 2, 4, 5}
    let B : Finset (ZMod 11) := {0, 1, 2, 3, 4}
    let S : Finset (ZMod 11) := {0, 1, 3}
    A.card = 5 ∧ B.card = 5 ∧ S ⊆ B ∧ S.card = 3 ∧ (A + S).card = 9 := by
  decide
