/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime

/-!
# Closed-profile growth on binary de Bruijn graphs

Tests of both growth bounds for all binary bigrams and of a positive period for the
restricted graph containing only the alternating bigrams.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Theorem 3.3.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime

open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn
open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime

/-- All binary bigrams have a quadratic upper bound. -/
theorem binary_upper : Asymptotics.IsBigO Filter.atTop
    (fun n => ((closedProfiles (Finset.univ : Finset (Fin 2 → Fin 2)) (n - 1)).ncard : ℝ))
    (fun n => (n : ℝ) ^ 2) := by
  have h := card_closedProfiles_isThetaPrime
    (Finset.univ : Finset (Fin 2 → Fin 2)) Finset.univ_nonempty isStronglyConnected_univ
  have hd : (Finset.univ : Finset (Fin 2 → Fin 2)).card -
      (nodes (Finset.univ : Finset (Fin 2 → Fin 2))).card = 2 := by
    simpa using (card_univ_sub_card_nodes_univ (α := Fin 2) (k := 1))
  simpa only [hd] using h.1

/-- All binary bigrams have a quadratic lower bound along a positive period. -/
theorem binary_lower : ∃ L : ℕ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
    L ∣ n - 2 + 1 →
      c * (n : ℝ) ^ 2 ≤ (closedProfiles (Finset.univ : Finset (Fin 2 → Fin 2)) (n - 1)).ncard := by
  have h := card_closedProfiles_isThetaPrime
    (Finset.univ : Finset (Fin 2 → Fin 2)) Finset.univ_nonempty isStronglyConnected_univ
  have hd : (Finset.univ : Finset (Fin 2 → Fin 2)).card -
      (nodes (Finset.univ : Finset (Fin 2 → Fin 2))).card = 2 := by
    simpa using (card_univ_sub_card_nodes_univ (α := Fin 2) (k := 1))
  simpa only [hd] using h.2

private def alternating : Finset (Fin 2 → Fin 2) :=
  Finset.univ.filter fun s => s 0 ≠ s 1

private theorem alternating_nonempty : alternating.Nonempty := by decide

private theorem alternating_connected : IsStronglyConnected alternating := by
  intro z hz z' hz'
  by_cases h : z = z'
  · exact h ▸ Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine ⟨![z 0, z' 0], ?_, ?_, ?_⟩
    · simp only [alternating, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      intro h0
      apply h
      funext i
      fin_cases i
      exact h0
    · funext i
      fin_cases i
      rfl
    · funext i
      fin_cases i
      rfl

/-- The alternating graph admits a lower bound with an even positive period. -/
theorem alternating_lower : ∃ L : ℕ, 0 < L ∧ 2 ∣ L ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in Filter.atTop, L ∣ n - 2 + 1 →
      c ≤ (closedProfiles (Finset.univ.filter fun s : Fin 2 → Fin 2 => s 0 ≠ s 1)
        (n - 1)).ncard := by
  have h := card_closedProfiles_isThetaPrime alternating alternating_nonempty alternating_connected
  have hd : alternating.card - (nodes alternating).card = 0 := by decide
  obtain ⟨L, hL, c, hc, hbound⟩ := h.2
  refine ⟨2 * L, Nat.mul_pos (by decide) hL, dvd_mul_right 2 L, c, hc, ?_⟩
  filter_upwards [hbound] with n hn
  intro hdiv
  have hLdiv : L ∣ n - 2 + 1 := (dvd_mul_left L 2).trans hdiv
  have hcount : c ≤ (closedProfiles alternating (n - 1)).ncard := by
    simpa only [hd, pow_zero, mul_one] using hn hLdiv
  simpa only [alternating] using hcount

end DomainsTest.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime
