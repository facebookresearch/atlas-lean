/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.DenseStarts

/-!
# Coverage and union bounds for corrupted read assembly

Some number of reads covers with probability at least `1 - δ`, so the coverage number attains
it; and an outcome event that holds whenever the sequence and the read starts each satisfy a
condition has probability at least one minus the two failure fractions. The bounds are derived
here.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Finset

variable {α : Type*}

-- Some number of reads covers with probability at least `1 - δ`.
private theorem exists_le_coverProb {n L : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, 1 - δ ≤ coverProb n L N := by
  classical
  set G := n - L + 1 with hG
  have hG0 : (0 : ℝ) < G := by exact_mod_cast Nat.succ_pos _
  -- the start `min p (G - 1)` covers `p`
  let s : Fin n → Fin G := fun p => ⟨min p (G - 1), by omega⟩
  have hs : ∀ (N : ℕ) (T : Fin N → Fin G), ¬ Covers L T →
      ∃ p : Fin n, ∀ i, T i ∉ ({s p} : Finset (Fin G)) := by
    intro N T hT
    simp only [Covers, not_forall, not_exists, not_and, not_lt] at hT
    obtain ⟨p, hp⟩ := hT
    refine ⟨p, fun i hi => ?_⟩
    rw [Finset.mem_singleton] at hi
    have h1 := hp i
    rw [hi] at h1
    simp only [s] at h1
    have hp' := p.isLt
    rcases le_total (p : ℕ) (G - 1) with h | h
    · rw [Nat.min_eq_left h] at h1; have := h1 (le_refl _); omega
    · rw [Nat.min_eq_right h] at h1; have := h1 (by omega); omega
  have hcount : ∀ N : ℕ, ((univ.filter fun T : Fin N → Fin G => ¬ Covers L T).card : ℝ) ≤
      n * ((G : ℝ) - 1) ^ N := by
    intro N
    have hsub : (univ.filter fun T : Fin N → Fin G => ¬ Covers L T) ⊆
        univ.biUnion fun p : Fin n => univ.filter fun T : Fin N → Fin G =>
          ∀ i, T i ∉ ({s p} : Finset (Fin G)) := by
      intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      obtain ⟨p, hp⟩ := hs N T hT
      simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨p, hp⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    simp only [card_filter_forall_notMem, card_singleton, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] at h1
    have h2 : ((G - 1 : ℕ) : ℝ) = (G : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    calc ((univ.filter fun T : Fin N → Fin G => ¬ Covers L T).card : ℝ)
        ≤ ((n * (G - 1) ^ N : ℕ) : ℝ) := by exact_mod_cast h1
      _ = n * ((G : ℝ) - 1) ^ N := by push_cast [h2]; ring
  -- `((G - 1) / G)^N → 0`
  have hq0 : 0 ≤ ((G : ℝ) - 1) / G := by
    apply div_nonneg _ hG0.le
    have : (1 : ℝ) ≤ G := by exact_mod_cast Nat.succ_pos _
    linarith
  have hq1 : ((G : ℝ) - 1) / G < 1 := by
    rw [div_lt_one hG0]; linarith
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (n + 1) by positivity) hq1
  refine ⟨N, ?_⟩
  have htot := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin N → Fin G))) (fun T => Covers L T)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at htot
  have htotR : ((univ.filter fun T : Fin N → Fin G => Covers L T).card : ℝ) +
      ((univ.filter fun T : Fin N → Fin G => ¬ Covers L T).card : ℝ) = (G : ℝ) ^ N := by
    exact_mod_cast htot
  have hGN : (0 : ℝ) < (G : ℝ) ^ N := pow_pos hG0 N
  unfold coverProb Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount
  rw [le_div_iff₀ hGN]
  have hc := hcount N
  have hpow : ((G : ℝ) - 1) ^ N = (((G : ℝ) - 1) / G) ^ N * (G : ℝ) ^ N := by
    rw [div_pow, div_mul_cancel₀ _ hGN.ne']
  rw [hpow] at hc
  have hnq : (n : ℝ) * (((G : ℝ) - 1) / G) ^ N ≤ δ := by
    have := mul_lt_mul_of_pos_left hN hn0
    rw [mul_div_cancel₀ _ hn0.ne'] at this
    have h0 : 0 ≤ (((G : ℝ) - 1) / G) ^ N := pow_nonneg hq0 N
    nlinarith
  nlinarith

-- The coverage number attains coverage probability `1 - δ`.
private theorem le_coverProb_coverageNumber {n L : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) {δ : ℝ}
    (hδ : 0 < δ) : 1 - δ ≤ coverProb n L (coverageNumber n L δ) :=
  Nat.sInf_mem (s := {N | 1 - δ ≤ coverProb n L N}) (exists_le_coverProb hL hLn hδ)

-- **Union bound for product events.** If every outcome whose sequence satisfies `P` and whose
-- starts satisfy `Q` lies in `S`, then `prob S` is at least one minus the two failure fractions.
private theorem one_sub_add_le_prob [Fintype α] [Nonempty α] {n L N : ℕ}
    (S : Set (Outcome α n L N)) (P : (Fin n → α) → Prop) (Q : (Fin N → Fin (n - L + 1)) → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ ω : Outcome α n L N, P ω.1 → Q ω.2 → ω ∈ S) :
    1 - (((univ.filter fun x => ¬ P x).card : ℝ) / (Fintype.card α : ℝ) ^ n +
      ((univ.filter fun T => ¬ Q T).card : ℝ) / ((n - L + 1 : ℕ) : ℝ) ^ N) ≤ prob S := by
  classical
  have hK0 : (0 : ℝ) < (Fintype.card α : ℝ) ^ n := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    positivity
  have hM0 : (0 : ℝ) < ((n - L + 1 : ℕ) : ℝ) ^ N := by
    have : (0 : ℝ) < ((n - L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    positivity
  have hP := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → α))) P
  have hQ := card_filter_add_card_filter_not (s := (univ : Finset (Fin N → Fin (n - L + 1)))) Q
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hP
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hQ
  have hsub : (univ.filter P) ×ˢ (univ.filter Q) ⊆ univ.filter fun ω => ω ∈ S := by
    intro ω hω
    simp only [mem_product, mem_filter, mem_univ, true_and] at hω ⊢
    exact h ω hω.1 hω.2
  have hcard : ((univ.filter P).card : ℝ) * (univ.filter Q).card ≤ Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast (card_product _ _).symm.le.trans (card_le_card hsub)
  have hcardO : (Fintype.card (Outcome α n L N) : ℝ) =
      (Fintype.card α : ℝ) ^ n * ((n - L + 1 : ℕ) : ℝ) ^ N := by
    simp [Outcome, Fintype.card_prod]
  have hPR : ((univ.filter P).card : ℝ) = (Fintype.card α : ℝ) ^ n -
      ((univ.filter fun x => ¬ P x).card : ℝ) := by
    have : ((univ.filter P).card : ℝ) + ((univ.filter fun x => ¬ P x).card : ℝ) =
        (Fintype.card α : ℝ) ^ n := by exact_mod_cast hP
    linarith
  have hQR : ((univ.filter Q).card : ℝ) = ((n - L + 1 : ℕ) : ℝ) ^ N -
      ((univ.filter fun T => ¬ Q T).card : ℝ) := by
    have : ((univ.filter Q).card : ℝ) + ((univ.filter fun T => ¬ Q T).card : ℝ) =
        ((n - L + 1 : ℕ) : ℝ) ^ N := by exact_mod_cast hQ
    linarith
  set a := ((univ.filter fun x => ¬ P x).card : ℝ)
  set b := ((univ.filter fun T => ¬ Q T).card : ℝ)
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have haK : a ≤ (Fintype.card α : ℝ) ^ n := by
    have : ((univ.filter P).card : ℝ) ≥ 0 := Nat.cast_nonneg _
    linarith
  have hbM : b ≤ ((n - L + 1 : ℕ) : ℝ) ^ N := by
    have : ((univ.filter Q).card : ℝ) ≥ 0 := Nat.cast_nonneg _
    linarith
  rw [prob, hcardO, le_div_iff₀ (by positivity)]
  rw [hPR, hQR] at hcard
  have e1 : (1 - (a / (Fintype.card α : ℝ) ^ n + b / ((n - L + 1 : ℕ) : ℝ) ^ N)) *
      ((Fintype.card α : ℝ) ^ n * ((n - L + 1 : ℕ) : ℝ) ^ N) =
      (Fintype.card α : ℝ) ^ n * ((n - L + 1 : ℕ) : ℝ) ^ N -
        a * ((n - L + 1 : ℕ) : ℝ) ^ N - (Fintype.card α : ℝ) ^ n * b := by
    field_simp
    ring
  rw [e1]
  nlinarith [mul_nonneg ha0 hb0]

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
