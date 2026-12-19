/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnComplete
import Mathlib.Tactic.NormNum

open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn
open WantedExt.Biology.ComputationalBiology.ProfileVectorsDeBruijnWanted

namespace DomainsTest.Biology.ComputationalBiology.ProfileVectorsDeBruijnComplete

private abbrev binTwoGrams : Finset (Fin 2 → Fin 2) := Finset.univ

private lemma binTwoGrams_nonempty : binTwoGrams.Nonempty :=
  ⟨fun _ => 0, Finset.mem_univ _⟩

private lemma binTwoGrams_stronglyConnected : IsStronglyConnected binTwoGrams :=
  isStronglyConnected_univ

private lemma zeroNode_mem : (fun _ : Fin 1 => (0 : Fin 2)) ∈ nodes binTwoGrams := by
  refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, ?_⟩)
  funext i; rfl

private lemma oneNode_mem : (fun _ : Fin 1 => (1 : Fin 2)) ∈ nodes binTwoGrams := by
  refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨fun _ => 1, Finset.mem_univ _, ?_⟩)
  funext i; rfl

/-- Positive test for `card_posSolutions_nonnegSolutions_isQuasiPolynomial` on binary 2-grams
(`|S| - |V(S)| = 2`). -/
example :
    ∃ p : ℕ, 0 < p ∧ p ∣ cycleLcm binTwoGrams ∧
      IsQuasiPolynomial (fun n => ((posSolutions binTwoGrams (n - 1)).ncard : ℚ))
        (binTwoGrams.card - (nodes binTwoGrams).card) p 3 ∧
      IsQuasiPolynomial (fun n => ((nonnegSolutions binTwoGrams (n - 1)).ncard : ℚ))
        (binTwoGrams.card - (nodes binTwoGrams).card) p 3 :=
  card_posSolutions_nonnegSolutions_isQuasiPolynomial binTwoGrams binTwoGrams_nonempty
    binTwoGrams_stronglyConnected

/-- Positive test for `card_profiles_isThetaPrime` on binary 2-grams. -/
example :
    IsThetaPrime 2 (fun n => ((profiles binTwoGrams (n - 1)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (binTwoGrams.card - (nodes binTwoGrams).card)) :=
  card_profiles_isThetaPrime binTwoGrams binTwoGrams_nonempty binTwoGrams_stronglyConnected

/-- Positive test for `card_profilesFrom_isThetaPrime` with prescribed first node `0`. -/
example :
    IsThetaPrime 2 (fun n => ((profilesFrom binTwoGrams (n - 1) (fun _ => 0)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (binTwoGrams.card - (nodes binTwoGrams).card)) :=
  card_profilesFrom_isThetaPrime binTwoGrams binTwoGrams_stronglyConnected _ zeroNode_mem

/-- Positive test for `card_profilesTo_isThetaPrime` with prescribed last node `1`. -/
example :
    IsThetaPrime 2 (fun n => ((profilesTo binTwoGrams (n - 1) (fun _ => 1)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (binTwoGrams.card - (nodes binTwoGrams).card)) :=
  card_profilesTo_isThetaPrime binTwoGrams binTwoGrams_stronglyConnected _ oneNode_mem

/-- Positive test for `card_profilesFromTo_self_isThetaPrime` with end node `0`. -/
example :
    IsThetaPrime 2
      (fun n => ((profilesFromTo binTwoGrams (n - 1) (fun _ => 0) (fun _ => 0)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (binTwoGrams.card - (nodes binTwoGrams).card)) :=
  card_profilesFromTo_self_isThetaPrime binTwoGrams binTwoGrams_stronglyConnected _ zeroNode_mem

/-- Positive test for `card_profiles_univ_isThetaPrime` on binary 2-grams (`q = 2, k = 1`,
degree `2 ^ 2 - 2 ^ 1 = 2`). -/
example :
    IsThetaPrime 2
        (fun n => ((profiles (Finset.univ : Finset (Fin 2 → Fin 2)) (n - 1)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (2 ^ 2 - 2 ^ 1)) ∧
      IsThetaPrime 2
        (fun n => ((closedProfiles (Finset.univ : Finset (Fin 2 → Fin 2)) (n - 1)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (2 ^ 2 - 2 ^ 1)) :=
  card_profiles_univ_isThetaPrime 2 1 (by norm_num)

/-- Positive test for `card_profiles_univ_isThetaPrime` on DNA 3-grams (`q = 4, k = 2`,
degree `4 ^ 3 - 4 ^ 2 = 48`). -/
example :
    IsThetaPrime 3
        (fun n => ((profiles (Finset.univ : Finset (Fin 3 → Fin 4)) (n - 2)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (4 ^ 3 - 4 ^ 2)) ∧
      IsThetaPrime 3
        (fun n => ((closedProfiles (Finset.univ : Finset (Fin 3 → Fin 4)) (n - 2)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (4 ^ 3 - 4 ^ 2)) :=
  card_profiles_univ_isThetaPrime 4 2 (by norm_num)

/-- Negative boundary test: dropping `IsStronglyConnected S` causes `card_profiles_isThetaPrime`
to fail. For the nonempty single-arc set `S = {![0, 1]}` (not strongly connected), no word of
length `n ≥ 3` has all 2-grams in `S`, so `|p𝓠(n;S)| = 0` for all `n ≥ 3`, which cannot satisfy
`Θ'(n ^ (|S| - |V(S)|))`. -/
example :
    let e01 : Fin 2 → Fin 2 := ![0, 1]
    let S : Finset (Fin 2 → Fin 2) := {e01}
    S.Nonempty ∧
      ¬ IsThetaPrime 2 (fun n => ((profiles S (n - 1)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
  intro e01 S
  refine ⟨⟨e01, Finset.mem_singleton_self e01⟩, ?_⟩
  rintro ⟨_, L, hL, c, hc, hlow⟩
  rw [Filter.eventually_atTop] at hlow
  obtain ⟨N0, hN0⟩ := hlow
  let n := (N0 + 2) * L + 1
  have hn : N0 ≤ n := by
    have : N0 + 2 ≤ (N0 + 2) * L := Nat.le_mul_of_pos_right (N0 + 2) hL
    omega
  have hdiv : L ∣ n - 2 + 1 := by
    have hge : 2 ≤ (N0 + 2) * L := by
      have := Nat.le_mul_of_pos_right (N0 + 2) hL; omega
    have h1 : n - 2 + 1 = (N0 + 2) * L := by dsimp only [n]; omega
    rw [h1, mul_comm]
    exact dvd_mul_right L (N0 + 2)
  have hle := hN0 n hn hdiv
  have hempty : profiles S (n - 1) = ∅ := by
    ext p
    simp only [profiles, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro x hxAll _
    have hn2 : 2 ≤ n - 1 := by
      have := Nat.le_mul_of_pos_right (N0 + 2) hL; omega
    have h0 : gram 1 (n - 1) x ⟨0, by omega⟩ = e01 :=
      Finset.mem_singleton.mp (hxAll ⟨0, by omega⟩)
    have h1 : gram 1 (n - 1) x ⟨1, by omega⟩ = e01 :=
      Finset.mem_singleton.mp (hxAll ⟨1, by omega⟩)
    have hx1a : x ⟨1, by omega⟩ = 1 := by
      have := congrFun h0 1
      simpa [gram, e01] using this
    have hx1b : x ⟨1, by omega⟩ = 0 := by
      have := congrFun h1 0
      simpa [gram, e01] using this
    rw [hx1a] at hx1b
    exact absurd hx1b (by decide)
  dsimp only at hle
  rw [hempty, Set.ncard_empty, Nat.cast_zero] at hle
  have hpos : (0 : ℝ) < c * (n : ℝ) ^ (S.card - (nodes S).card) :=
    mul_pos hc (pow_pos (by exact_mod_cast (by omega : 0 < n)) _)
  linarith

end DomainsTest.Biology.ComputationalBiology.ProfileVectorsDeBruijnComplete
