/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import MathlibExt.Combinatorics.Words.LetterPositionReconstruction
import MathlibExt.Combinatorics.Words.RelativePositionInjective
import MathlibExt.Combinatorics.Words.FibonacciDeletion
import MathlibExt.Combinatorics.Words.ThueMorseRelativePosition

/-!
# Gap codings of binary words

For words starting with `true` in which both letters occur infinitely often, simultaneous
letter-position gap codings characterize the Fibonacci and alternating words. Injective
codings characterize the Fibonacci word.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 46
(`jis-2025-25.1.5-thm-46`).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem coded_gap_at {w : ℕ → Bool} {α : Bool} {σ : Bool → ℕ}
    (hσ : ∀ n, 1 ≤ n → letterPosition w α (n + 1) - letterPosition w α n = σ (w (n - 1)))
    (i j : ℕ) (hi : w i = α) (hj : w j = α)
    (hc : Nat.count (fun k => w k = α) j = Nat.count (fun k => w k = α) i + 1) :
    j - i = σ (w (Nat.count (fun k => w k = α) i)) := by
  have h := hσ (Nat.count (fun k => w k = α) i + 1) (by omega)
  simp only [letterPosition, Nat.add_sub_cancel] at h
  rw [← hc, Nat.nth_count (p := fun k => w k = α) hj,
    Nat.nth_count (p := fun k => w k = α) hi] at h
  exact h

private theorem coding_true_ne_one {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = true) {σ : Bool → ℕ}
    (hσ : ∀ n, 1 ≤ n → letterPosition w true (n + 1) - letterPosition w true n = σ (w (n - 1))) :
    σ true ≠ 1 := by
  intro hσ₁
  have hpos (n : ℕ) : Nat.nth (fun i => w i = true) n = n := by
    induction n with
    | zero => simpa only [letterPosition, Nat.sub_self] using letterPosition_one_of_head h₀
    | succ n ih =>
      have hn : w n = true := by
        simpa only [ih] using Nat.nth_mem_of_infinite hw.1 n
      have h := hσ (n + 1) (by omega)
      simp only [letterPosition, Nat.add_sub_cancel, ih, hn, hσ₁] at h
      omega
  obtain ⟨n, hn⟩ := hw.2.nonempty
  change w n = false at hn
  have ha := Nat.nth_mem_of_infinite hw.1 n
  rw [hpos, hn] at ha
  contradiction

private theorem coding_false_not_constant_one {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = true) {σ : Bool → ℕ}
    (hσ : ∀ n, 1 ≤ n → letterPosition w false (n + 1) - letterPosition w false n = σ (w (n - 1))) :
    ¬ (σ true = 1 ∧ σ false = 1) := by
  rintro ⟨ht, hf⟩
  have hinf := ((exists_word_letterPosition_eq_iff (letterPosition w false)).2.mp
    ⟨w, hw, h₀, fun _ _ => rfl⟩).2.2
  obtain ⟨n, hn, hg⟩ := hinf.nonempty
  have h := hσ n hn
  cases hval : w (n - 1) <;> simp only [hval] at h <;> omega

private theorem coding_values {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = true) (σa σb : Bool → ℕ)
    (ha : ∀ n, 1 ≤ n → letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)))
    (hb : ∀ n, 1 ≤ n → letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) :
    (σa true = 2 ∧ σa false = 1 ∧ σb true = 3 ∧ σb false = 2) ∨
      (σa true = 2 ∧ σa false = 2 ∧ σb true = 2 ∧ σb false = 2) := by
  have hna := coding_true_ne_one hw h₀ ha
  have hnb := coding_false_not_constant_one hw h₀ hb
  cases h1 : w 1 with
  | false =>
    cases h2 : w 2 with
    | false =>
      have hbt : σb true = 1 := by
        simpa [Nat.count_succ, h₀] using
          (coded_gap_at hb 1 2 h1 h2 (by simp [Nat.count_succ, h₀, h1])).symm
      cases h3 : w 3 with
      | false =>
        have hbf : σb false = 1 := by
          simpa [Nat.count_succ, h₀, h1] using
            (coded_gap_at hb 2 3 h2 h3 (by simp [Nat.count_succ, h₀, h1, h2])).symm
        exact False.elim (hnb ⟨by omega, by omega⟩)
      | true =>
        have hat : σa true = 3 := by
          simpa [Nat.count_succ, h₀] using
            (coded_gap_at ha 0 3 h₀ h3 (by simp [Nat.count_succ, h₀, h1, h2])).symm
        cases h4 : w 4 with
        | false =>
          have hbf : σb false = 2 := by
            simpa [Nat.count_succ, h₀, h1] using
              (coded_gap_at hb 2 4 h2 h4 (by simp [Nat.count_succ, h₀, h1, h2, h3])).symm
          cases h5 : w 5 with
          | false =>
            have hbf : σb false = 1 := by
              simpa [Nat.count_succ, h₀, h1, h2, h3] using
                (coded_gap_at hb 4 5 h4 h5 (by simp [Nat.count_succ, h₀, h1, h2, h3, h4])).symm
            omega
          | true =>
            have haf : σa false = 2 := by
              simpa [Nat.count_succ, h₀, h1, h2] using
                (coded_gap_at ha 3 5 h3 h5 (by simp [Nat.count_succ, h₀, h1, h2, h3, h4])).symm
            cases h6 : w 6 with
            | false =>
              cases h7 : w 7 with
              | false =>
                cases h8 : w 8 with
                | false =>
                  have hbf : σb false = 1 := by
                    simpa [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6] using
                      (coded_gap_at hb 7 8 h7 h8
                        (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6, h7])).symm
                  omega
                | true =>
                  have haf : σa false = 3 := by
                    simpa [Nat.count_succ, h₀, h1, h2, h3, h4] using
                      (coded_gap_at ha 5 8 h5 h8
                        (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6, h7])).symm
                  omega
              | true =>
                cases h8 : w 8 with
                | false =>
                  have hbt : σb true = 2 := by
                    simpa [Nat.count_succ, h₀, h1, h2, h3, h4, h5] using
                      (coded_gap_at hb 6 8 h6 h8
                        (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6, h7])).symm
                  omega
                | true =>
                  have hat : σa true = 1 := by
                    simpa [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6] using
                      (coded_gap_at ha 7 8 h7 h8
                        (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6, h7])).symm
                  omega
            | true =>
              have haf : σa false = 1 := by
                simpa [Nat.count_succ, h₀, h1, h2, h3, h4] using
                  (coded_gap_at ha 5 6 h5 h6
                    (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5])).symm
              omega
        | true =>
          have haf : σa false = 1 := by
            simpa [Nat.count_succ, h₀, h1, h2] using
              (coded_gap_at ha 3 4 h3 h4 (by simp [Nat.count_succ, h₀, h1, h2, h3])).symm
          cases h5 : w 5 with
          | false =>
            have hbf : σb false = 3 := by
              simpa [Nat.count_succ, h₀, h1] using
                (coded_gap_at hb 2 5 h2 h5 (by simp [Nat.count_succ, h₀, h1, h2, h3, h4])).symm
            cases h6 : w 6 with
            | false =>
              have hbf : σb false = 1 := by
                simpa [Nat.count_succ, h₀, h1, h2, h3, h4] using
                  (coded_gap_at hb 5 6 h5 h6
                    (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5])).symm
              omega
            | true =>
              have haf : σa false = 2 := by
                simpa [Nat.count_succ, h₀, h1, h2, h3] using
                  (coded_gap_at ha 4 6 h4 h6
                    (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5])).symm
              omega
          | true =>
            cases h6 : w 6 with
            | false =>
              have hbf : σb false = 4 := by
                simpa [Nat.count_succ, h₀, h1] using
                  (coded_gap_at hb 2 6 h2 h6
                    (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5])).symm
              cases h7 : w 7 with
              | false =>
                have hbf : σb false = 1 := by
                  simpa [Nat.count_succ, h₀, h1, h2, h3, h4, h5] using
                    (coded_gap_at hb 6 7 h6 h7
                      (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6])).symm
                omega
              | true =>
                have hat : σa true = 2 := by
                  simpa [Nat.count_succ, h₀, h1, h2, h3, h4] using
                    (coded_gap_at ha 5 7 h5 h7
                      (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6])).symm
                omega
            | true =>
              have hat : σa true = 1 := by
                simpa [Nat.count_succ, h₀, h1, h2, h3, h4] using
                  (coded_gap_at ha 5 6 h5 h6
                    (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5])).symm
              omega
    | true =>
      have hat : σa true = 2 := by
        simpa [Nat.count_succ, h₀] using
          (coded_gap_at ha 0 2 h₀ h2 (by simp [Nat.count_succ, h₀, h1])).symm
      cases h3 : w 3 with
      | false =>
        have hbt : σb true = 2 := by
          simpa [Nat.count_succ, h₀] using
            (coded_gap_at hb 1 3 h1 h3 (by simp [Nat.count_succ, h₀, h1, h2])).symm
        cases h4 : w 4 with
        | false =>
          have hbf : σb false = 1 := by
            simpa [Nat.count_succ, h₀, h1, h2] using
              (coded_gap_at hb 3 4 h3 h4 (by simp [Nat.count_succ, h₀, h1, h2, h3])).symm
          cases h5 : w 5 with
          | false =>
            have hbt : σb true = 1 := by
              simpa [Nat.count_succ, h₀, h1, h2, h3] using
                (coded_gap_at hb 4 5 h4 h5 (by simp [Nat.count_succ, h₀, h1, h2, h3, h4])).symm
            omega
          | true =>
            have haf : σa false = 3 := by
              simpa [Nat.count_succ, h₀, h1] using
                (coded_gap_at ha 2 5 h2 h5 (by simp [Nat.count_succ, h₀, h1, h2, h3, h4])).symm
            cases h6 : w 6 with
            | false =>
              cases h7 : w 7 with
              | false =>
                cases h8 : w 8 with
                | false =>
                  cases h9 : w 9 with
                  | false =>
                    have hbt : σb true = 1 := by
                      simpa [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6, h7] using
                        (coded_gap_at hb 8 9 h8 h9
                          (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6, h7, h8])).symm
                    omega
                  | true =>
                    have hat : σa true = 4 := by
                      simpa [Nat.count_succ, h₀, h1, h2, h3, h4] using
                        (coded_gap_at ha 5 9 h5 h9
                          (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6, h7, h8])).symm
                    omega
                | true =>
                  have hat : σa true = 3 := by
                    simpa [Nat.count_succ, h₀, h1, h2, h3, h4] using
                      (coded_gap_at ha 5 8 h5 h8
                        (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6, h7])).symm
                  omega
              | true =>
                cases h8 : w 8 with
                | false =>
                  have hbf : σb false = 2 := by
                    simpa [Nat.count_succ, h₀, h1, h2, h3, h4, h5] using
                      (coded_gap_at hb 6 8 h6 h8
                        (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6, h7])).symm
                  omega
                | true =>
                  have haf : σa false = 1 := by
                    simpa [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6] using
                      (coded_gap_at ha 7 8 h7 h8
                        (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5, h6, h7])).symm
                  omega
            | true =>
              have hat : σa true = 1 := by
                simpa [Nat.count_succ, h₀, h1, h2, h3, h4] using
                  (coded_gap_at ha 5 6 h5 h6
                    (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5])).symm
              omega
        | true =>
          have haf : σa false = 2 := by
            simpa [Nat.count_succ, h₀, h1] using
              (coded_gap_at ha 2 4 h2 h4 (by simp [Nat.count_succ, h₀, h1, h2, h3])).symm
          cases h5 : w 5 with
          | false =>
            have hbf : σb false = 2 := by
              simpa [Nat.count_succ, h₀, h1, h2] using
                (coded_gap_at hb 3 5 h3 h5 (by simp [Nat.count_succ, h₀, h1, h2, h3, h4])).symm
            exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
          | true =>
            have hat : σa true = 1 := by
              simpa [Nat.count_succ, h₀, h1, h2, h3] using
                (coded_gap_at ha 4 5 h4 h5 (by simp [Nat.count_succ, h₀, h1, h2, h3, h4])).symm
            omega
      | true =>
        have haf : σa false = 1 := by
          simpa [Nat.count_succ, h₀, h1] using
            (coded_gap_at ha 2 3 h2 h3 (by simp [Nat.count_succ, h₀, h1, h2])).symm
        cases h4 : w 4 with
        | false =>
          have hbt : σb true = 3 := by
            simpa [Nat.count_succ, h₀] using
              (coded_gap_at hb 1 4 h1 h4 (by simp [Nat.count_succ, h₀, h1, h2, h3])).symm
          cases h5 : w 5 with
          | false =>
            have hbf : σb false = 1 := by
              simpa [Nat.count_succ, h₀, h1, h2, h3] using
                (coded_gap_at hb 4 5 h4 h5 (by simp [Nat.count_succ, h₀, h1, h2, h3, h4])).symm
            cases h6 : w 6 with
            | false =>
              have hbt : σb true = 1 := by
                simpa [Nat.count_succ, h₀, h1, h2, h3, h4] using
                  (coded_gap_at hb 5 6 h5 h6
                    (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5])).symm
              omega
            | true =>
              have hat : σa true = 3 := by
                simpa [Nat.count_succ, h₀, h1, h2] using
                  (coded_gap_at ha 3 6 h3 h6
                    (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5])).symm
              omega
          | true =>
            cases h6 : w 6 with
            | false =>
              have hbf : σb false = 2 := by
                simpa [Nat.count_succ, h₀, h1, h2, h3] using
                  (coded_gap_at hb 4 6 h4 h6
                    (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5])).symm
              exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
            | true =>
              have hat : σa true = 1 := by
                simpa [Nat.count_succ, h₀, h1, h2, h3, h4] using
                  (coded_gap_at ha 5 6 h5 h6
                    (by simp [Nat.count_succ, h₀, h1, h2, h3, h4, h5])).symm
              omega
        | true =>
          have hat : σa true = 1 := by
            simpa [Nat.count_succ, h₀, h1, h2] using
              (coded_gap_at ha 3 4 h3 h4 (by simp [Nat.count_succ, h₀, h1, h2, h3])).symm
          omega
  | true =>
    have hat : σa true = 1 := by
      simpa [Nat.count_succ, h₀] using
        (coded_gap_at ha 0 1 h₀ h1 (by simp [Nat.count_succ, h₀])).symm
    omega

private theorem infinite_of_positive_gaps (w : ℕ → Bool) (α : Bool)
    (h : ∀ n, 1 ≤ n → 0 < letterPosition w α (n + 1) - letterPosition w α n) :
    {i | w i = α}.Infinite := by
  intro hf
  have hgap := h (hf.toFinset.card + 1) (by omega)
  have hzero : letterPosition w α (hf.toFinset.card + 1 + 1) = 0 := by
    simp only [letterPosition, Nat.add_sub_cancel]
    exact Nat.nth_of_card_le hf (by omega)
  rw [hzero, Nat.zero_sub] at hgap
  omega

private theorem fibonacci_infinite : BothLettersInfinite (fun i => !fibInf i) := by
  have h := fibonacciWord_letterPosition_diff
  constructor
  · apply infinite_of_positive_gaps
    intro n hn
    rw [h.1 n hn]
    split <;> omega
  · apply infinite_of_positive_gaps
    intro n hn
    rw [h.2.1 n hn]
    split <;> omega

private theorem alternating_count (α : Bool) (k : ℕ) :
    Nat.count (fun i => decide (i % 2 = 0) = α) (2 * k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show 2 * k + 2 = (2 * k + 1) + 1 by omega,
      Nat.count_succ, Nat.count_succ, ih]
    cases α <;> simp [Nat.add_mod]

private theorem alternating_position (α : Bool) (k : ℕ) :
    letterPosition (fun i => decide (i % 2 = 0)) α (k + 1) = 2 * k + (!α).toNat := by
  have hc : Nat.count (fun i => decide (i % 2 = 0) = α) (2 * k + (!α).toNat) = k := by
    cases α
    · simp only [Bool.not_false, Bool.toNat_true, Nat.count_succ, alternating_count]
      simp
    · simpa using alternating_count true k
  have hl : decide ((2 * k + (!α).toNat) % 2 = 0) = α := by
    cases α <;> simp [Nat.add_mod]
  simpa only [letterPosition, Nat.add_sub_cancel, hc] using
    Nat.nth_count (p := fun i => decide (i % 2 = 0) = α) hl

private theorem alternating_gap (α : Bool) (n : ℕ) (hn : 1 ≤ n) :
    letterPosition (fun i => decide (i % 2 = 0)) α (n + 1) -
      letterPosition (fun i => decide (i % 2 = 0)) α n = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [alternating_position, alternating_position]
  omega

private theorem alternating_infinite : BothLettersInfinite (fun i => decide (i % 2 = 0)) := by
  constructor <;> apply infinite_of_positive_gaps <;> intro n hn <;>
    rw [alternating_gap _ n hn] <;> omega

private theorem coding_head {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = true) {σ : Bool → ℕ}
    (ha : ∀ n, 1 ≤ n → letterPosition w true (n + 1) - letterPosition w true n = σ (w (n - 1))) :
    w 1 = false := by
  cases h₁ : w 1 with
  | false => rfl
  | true =>
    have h := coded_gap_at ha 0 1 h₀ h₁ (by simp [Nat.count_succ, h₀])
    have hna := coding_true_ne_one hw h₀ ha
    simp only [Nat.count_zero, h₀] at h
    omega

private theorem relative_position_step {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (n : ℕ) (hn : 1 ≤ n) :
    relativePosition w (n + 1) - relativePosition w n =
      (↑(letterPosition w false (n + 1) - letterPosition w false n) : ℤ) -
        ↑(letterPosition w true (n + 1) - letterPosition w true n) := by
  have hmono (α : Bool) : letterPosition w α n ≤ letterPosition w α (n + 1) := by
    have hi : {i | w i = α}.Infinite := by
      cases α with
      | false => exact hw.2
      | true => exact hw.1
    exact Nat.nth_monotone hi (by omega)
  simp only [relativePosition, Nat.cast_sub (hmono false), Nat.cast_sub (hmono true)]
  omega

private theorem word_of_coding_values {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = true) (σa σb : Bool → ℕ)
    (ha : ∀ n, 1 ≤ n → letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)))
    (hb : ∀ n, 1 ≤ n → letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) :
    w = (fun i => !fibInf i) ∨ w = (fun i => decide (i % 2 = 0)) := by
  have hfirst := relativePosition_one_of_head_ab h₀ (coding_head hw h₀ ha)
  rcases coding_values hw h₀ σa σb ha hb with ⟨haa, hab, hba, hbb⟩ | ⟨haa, hab, hba, hbb⟩
  · left
    apply (eq_iff_relativePosition_eq hw fibonacci_infinite).2
    intro n hn
    rw [fibonacciWord_letterPosition_diff.2.2 n hn]
    have hr (k : ℕ) : relativePosition w (k + 1) = k + 1 := by
      induction k with
      | zero => exact hfirst
      | succ k ih =>
        have hstep := relative_position_step hw (k + 1) (by omega)
        rw [ha _ (by omega), hb _ (by omega)] at hstep
        cases hv : w k <;> simp only [Nat.add_sub_cancel, hv, haa, hab, hba, hbb] at hstep <;>
          omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact hr k
  · right
    apply (eq_iff_relativePosition_eq hw alternating_infinite).2
    intro n hn
    have hr (k : ℕ) : relativePosition w (k + 1) = 1 := by
      induction k with
      | zero => exact hfirst
      | succ k ih =>
        have hstep := relative_position_step hw (k + 1) (by omega)
        rw [ha _ (by omega), hb _ (by omega)] at hstep
        cases hv : w k <;> simp only [Nat.add_sub_cancel, hv, haa, hab, hba, hbb] at hstep <;>
          omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hr, relativePosition, alternating_position, alternating_position]
    simp

/-- **Gap codings single out the Fibonacci word among words starting with $a$.** Let
$w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite binary word over the letters $a$ and $b$ in which
both letters occur infinitely often and $\ell_0 = a$. For a letter $\alpha$ let $p_\alpha(n)$ be
the position (counting from $0$) of the $n$-th occurrence of $\alpha$ in $w$ and
$\Delta p_\alpha(n) = p_\alpha(n+1) - p_\alpha(n)$. Call $\Delta p_a$ and $\Delta p_b$ codings of
$w$ if there are maps $\sigma_a, \sigma_b$ from $\{a, b\}$ to the natural numbers with
$\Delta p_a(n) = \sigma_a(\ell_{n-1})$ and $\Delta p_b(n) = \sigma_b(\ell_{n-1})$ for all
$n \ge 1$, and injective codings if moreover $\sigma_a$ and $\sigma_b$ are injective. Let
$f = abaab\cdots$ be the infinite Fibonacci word written with $a$ for $0$ and $b$ for $1$. Then
$\Delta p_a$ and $\Delta p_b$ are codings of $w$ if and only if $w = f$ or $w = (ab)^\omega$, and
they are injective codings of $w$ if and only if $w = f$.

The second part drops the paper's word "aperiodic": for $(ab)^\omega$ the sequences $\Delta p_a$
and $\Delta p_b$ are constant, so they are not injective codings, and the characterization holds
for every such $w$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 46
(`jis-2025-25.1.5-thm-46`). -/
public theorem letterPosition_diff_codings_iff_fibonacci {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = true) :
    ((∃ σa σb : Bool → ℕ, ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
        w = (fun i => !fibInf i) ∨ w = fun i => decide (i % 2 = 0)) ∧
      ((∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
        ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
        w = (fun i => !fibInf i))
    := by
  have hf : ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
      ∀ n, 1 ≤ n →
        letterPosition (fun i => !fibInf i) true (n + 1) -
          letterPosition (fun i => !fibInf i) true n = σa ((!fibInf (n - 1))) ∧
        letterPosition (fun i => !fibInf i) false (n + 1) -
          letterPosition (fun i => !fibInf i) false n = σb ((!fibInf (n - 1))) := by
    refine ⟨(fun b => if b then 2 else 1), (fun b => if b then 3 else 2), ?_, ?_, ?_⟩
    · intro a b h
      cases a <;> cases b <;> simp_all
    · intro a b h
      cases a <;> cases b <;> simp_all
    · exact fun n hn => ⟨fibonacciWord_letterPosition_diff.1 n hn,
        fibonacciWord_letterPosition_diff.2.1 n hn⟩
  constructor
  · constructor
    · rintro ⟨σa, σb, hσ⟩
      exact word_of_coding_values hw h₀ σa σb (fun n hn => (hσ n hn).1)
        (fun n hn => (hσ n hn).2)
    · rintro (rfl | rfl)
      · obtain ⟨σa, σb, _, _, hσ⟩ := hf
        exact ⟨σa, σb, hσ⟩
      · exact ⟨fun _ => 2, fun _ => 2, fun n hn =>
          ⟨alternating_gap true n hn, alternating_gap false n hn⟩⟩
  · constructor
    · rintro ⟨σa, σb, hinja, _, hσ⟩
      have ha := fun n hn => (hσ n hn).1
      have hb := fun n hn => (hσ n hn).2
      rcases coding_values hw h₀ σa σb ha hb with h | h
      · rcases word_of_coding_values hw h₀ σa σb ha hb with hfib | halt
        · exact hfib
        · subst w
          have hg := ha 2 (by omega)
          rw [alternating_gap true 2 (by omega)] at hg
          simp only [Nat.reduceSub, Nat.reduceMod, Nat.one_ne_zero, decide_false] at hg
          omega
      · have he : true = false := hinja (h.1.trans h.2.1.symm)
        contradiction
    · rintro rfl
      exact hf

end

end MetaMathlibExt
