/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Words.ThueMorseQuartoFactors

open InfiniteWord MetaMathlibExt

-- Both words have exactly the empty factor at length zero, so there are no new factors.
example : wordFactorComplexity thueMorseQuarto 0 = 1 ∧ wordFactorComplexity thueMorse 0 = 1 ∧
    (factorSet thueMorseQuarto 0 \ factorSet thueMorse 0).ncard = 0 := by
  refine ⟨wordFactorComplexity_zero _, wordFactorComplexity_zero _, ?_⟩
  have h : factorSet thueMorseQuarto 0 ⊆ factorSet thueMorse 0 := by
    intro v _
    exact mem_factorSet.mpr ⟨0, funext fun i => Fin.elim0 i⟩
  rw [Set.sdiff_eq_empty.mpr h, Set.ncard_empty]

-- The prefix 0110 of Thue–Morse occurs at position 24 of Quarto (two new leading ones).
-- Compute the two occurrences independently from the public XOR formula and Quarto recurrence.
example : factor thueMorse 4 0 = ![false, true, true, false] ∧
    factor thueMorseQuarto 4 24 = ![false, true, true, false] := by
  have hprefix : [thueMorseQuarto 0, thueMorseQuarto 1, thueMorseQuarto 2, thueMorseQuarto 3] =
      [false, true, false, true] := by
    simpa [List.range_succ, List.take_succ_cons] using
      congrArg (List.take 4) thueMorseQuarto_small
  have hbits : thueMorseQuarto 0 = false ∧ thueMorseQuarto 1 = true ∧
      thueMorseQuarto 2 = false ∧ thueMorseQuarto 3 = true := by simpa using hprefix
  obtain ⟨h0, h1, h2, h3⟩ := hbits
  have h6 : thueMorseQuarto 6 = false := by
    simpa [h2] using (thueMorseQuarto_rec 1).2.2.1
  have h12 : thueMorseQuarto 12 = true := by
    simpa [h3] using (thueMorseQuarto_rec 3).1 (by decide)
  constructor
  · ext i
    fin_cases i <;> simp only [factor_apply, Nat.zero_add]
    · simpa [show Nat.log 2 0 % 2 = 0 by decide] using (thueMorseQuarto_eq_xor 0).symm.trans h0
    · simpa [show Nat.log 2 1 % 2 = 0 by decide] using (thueMorseQuarto_eq_xor 1).symm.trans h1
    · simpa [show Nat.log 2 2 % 2 = 1 by decide] using (thueMorseQuarto_eq_xor 2).symm.trans h2
    · simpa [show Nat.log 2 3 % 2 = 1 by decide] using (thueMorseQuarto_eq_xor 3).symm.trans h3
  · obtain ⟨h24, h25, h26, h27⟩ := thueMorseQuarto_rec 6
    ext i
    fin_cases i
    · simpa [h6] using h24 (by decide)
    · simpa [h6] using h25 (by decide)
    · simpa [h12] using h26
    · simpa [h12] using h27

private theorem quarto_aligned_complement (n : ℕ) :
    thueMorseQuarto (2 * n + 1) = !thueMorseQuarto (2 * n) := by
  by_cases hn : n = 0
  · subst n
    have h := congrArg (List.take 2) thueMorseQuarto_small
    simp [List.range_succ, List.take_succ_cons] at h
    simp [h.1, h.2]
  let m := n / 2
  obtain hm | hm : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
  · rw [show 2 * n + 1 = 4 * m + 1 by omega, show 2 * n = 4 * m by omega,
      (thueMorseQuarto_rec m).1 (by omega), (thueMorseQuarto_rec m).2.1 (by omega)]
  · rw [show 2 * n + 1 = 4 * m + 3 by omega, show 2 * n = 4 * m + 2 by omega,
      (thueMorseQuarto_rec m).2.2.1, (thueMorseQuarto_rec m).2.2.2]

-- Derive the doubling step from the public recurrence instead of unfolding the sequence.
private theorem quarto_double_complement (n : ℕ) (hn : 0 < n) :
    thueMorseQuarto (2 * n) = !thueMorseQuarto n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let m := n / 2
    obtain hm | hm : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
    · rw [hm, show 2 * (2 * m) = 4 * m by omega, (thueMorseQuarto_rec m).1 (by omega),
        ih m (by omega) (by omega), Bool.not_not]
    · rw [hm, show 2 * (2 * m + 1) = 4 * m + 2 by omega, (thueMorseQuarto_rec m).2.2.1,
        quarto_aligned_complement, Bool.not_not]

private theorem thueMorse_at_double (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  by_cases hn : n = 0
  · simp [hn]
  have hlog : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
    rw [Nat.mul_comm 2 n, Nat.log_mul_base Nat.one_lt_two hn]
  have flip (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
    simp only [← decide_not, decide_eq_decide]
    omega
  have h := quarto_double_complement n (by omega)
  rw [thueMorseQuarto_eq_xor, thueMorseQuarto_eq_xor, hlog, flip, ← Bool.xor_not] at h
  exact Bool.xor_left_inj.mp h

private theorem thueMorse_aligned_complement (n : ℕ) :
    thueMorse (2 * n + 1) = !thueMorse (2 * n) := by
  have hlog : Nat.log 2 (2 * n + 1) = Nat.log 2 (2 * n) := by
    by_cases hn : n = 0
    · subst n
      decide
    change Nat.log 2 (Nat.bit true n) = Nat.log 2 (Nat.bit false n)
    rw [Nat.log_two_bit hn, Nat.log_two_bit hn]
  have h := quarto_aligned_complement n
  have xor_flip (a b : Bool) : (!(xor a b)) = xor (!a) b := by cases a <;> cases b <;> rfl
  rw [thueMorseQuarto_eq_xor, thueMorseQuarto_eq_xor, hlog, xor_flip] at h
  exact Bool.xor_left_inj.mp h

-- Quarto has 10110010 at position 1. At an even Thue–Morse start, its `11` at offset 2
-- is an aligned pair. At an odd start, decoding aligned pairs gives `00100`, starting
-- with the pair that ends at the first bit. Its two `00` pairs cannot both be unaligned.
example : 0 < (factorSet thueMorseQuarto 8 \ factorSet thueMorse 8).ncard := by
  let w : Fin 8 → Bool := ![true, false, true, true, false, false, true, false]
  have hfinite : (factorSet thueMorseQuarto 8 \ factorSet thueMorse 8).Finite :=
    (finite_factorSet thueMorseQuarto 8).subset Set.sdiff_subset
  refine (Set.ncard_pos hfinite).2 ⟨w, mem_factorSet.mpr ⟨1, ?_⟩, ?_⟩
  · have h := congrArg (fun l : List Bool => (l.drop 1).take 8) thueMorseQuarto_small
    simp [List.range_succ, List.drop_succ_cons, List.take_succ_cons] at h
    ext i
    fin_cases i <;> simp_all [w]
  · intro hw
    obtain ⟨s, hs⟩ := mem_factorSet.mp hw
    have atPos (i : Fin 8) : thueMorse (s + i) = w i := by
      simpa only [factor_apply] using congrFun hs i
    let m := s / 2
    obtain hstart | hstart : s = 2 * m ∨ s = 2 * m + 1 := by dsimp [m]; omega
    · have h := thueMorse_aligned_complement (m + 1)
      rw [show 2 * (m + 1) + 1 = s + 3 by omega, show 2 * (m + 1) = s + 2 by omega,
        show thueMorse (s + 3) = true from atPos 3, show thueMorse (s + 2) = true from atPos 2] at h
      contradiction
    · have hfirst : thueMorse m = false := by
        have h := thueMorse_aligned_complement m
        rw [thueMorse_at_double, ← hstart, show thueMorse s = true from atPos 0] at h
        simpa using (congrArg Bool.not h).symm
      have next (j : ℕ) : thueMorse (s + (2 * j + 1)) = thueMorse (m + j + 1) := by
        rw [show s + (2 * j + 1) = 2 * (m + j + 1) by omega, thueMorse_at_double]
      have h₁ : thueMorse (m + 1) = false := (next 0).symm.trans (atPos 1)
      have h₃ : thueMorse (m + 3) = false := (next 2).symm.trans (atPos 5)
      have h₄ : thueMorse (m + 4) = false := (next 3).symm.trans (atPos 7)
      let k := m / 2
      obtain hm | hm : m = 2 * k ∨ m = 2 * k + 1 := by dsimp [k]; omega
      · have h := thueMorse_aligned_complement k
        rw [← hm, hfirst, h₁] at h
        contradiction
      · have h := thueMorse_aligned_complement (k + 2)
        rw [show 2 * (k + 2) + 1 = m + 4 by omega, show 2 * (k + 2) = m + 3 by omega, h₃, h₄] at h
        contradiction

example : wordFactorComplexity thueMorseQuarto 4 = wordFactorComplexity thueMorse 4 +
    (factorSet thueMorseQuarto 4 \ factorSet thueMorse 4).ncard :=
  thueMorseQuarto_complexity_eq 4
