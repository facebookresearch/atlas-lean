/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralPellBisectors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.Pell
import MathlibExt.NumberTheory.Diophantine.BisectorEquationIntZero
import MathlibExt.NumberTheory.Diophantine.BisectorEquationPythagorean
import MathlibExt.NumberTheory.Diophantine.NegativePellGcd
import MathlibExt.NumberTheory.Diophantine.NegativePellRational
import MathlibExt.NumberTheory.Diophantine.GeneralPellClasses
import MathlibExt.NumberTheory.GeneralPellBisectorsRatSolution
import MathlibExt.NumberTheory.NegativePellDivisibility
import MathlibExt.NumberTheory.GeneralPellBisectorsBisectorEquationFormTen
import MathlibExt.NumberTheory.GeneralPellBisectorsBisectorEquationFormNine

/-!
# Divisibility between terms of the negative Pell sequence

Let `d > 1` be a natural number such that `x^2 - d y^2 = -1` has an integral solution, let
`(X, Y)` be its solution in natural numbers with least positive `Y`, and write
`(X + Y√d)^n = f_n + g_n √d`. For natural numbers `0 < n ≤ m`, `f_n` divides `f_m` if and
only if either `d = 2` and `n = 1`, or `n` divides `m` and `m / n` is odd
(`MetaMathlibExt.negPellF_dvd_iff`).

## References

- Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
  Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 11(c).
-/

namespace MetaMathlibExt

@[expose] public section

namespace negPellF_dvd_iff

/-- An integral solution gives positivity and the norm equation for the fundamental solution. -/
private theorem fund {d : ℕ} (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) :
    0 < negPellFundX d ∧ 0 < negPellFundY d ∧
      negPellFundX d ^ 2 + 1 = d * negPellFundY d ^ 2 := by
  obtain ⟨x, y, hxy⟩ := hneg
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hxy
    linarith [sq_nonneg x]
  have habs : (x.natAbs : ℤ) ^ 2 + 1 = (d : ℤ) * (y.natAbs : ℤ) ^ 2 := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]
    linarith
  have ⟨hY, hnorm⟩ := negPellFund_spec (d := d)
    ⟨y.natAbs, Int.natAbs_pos.mpr hy0, x.natAbs, by exact_mod_cast habs⟩
  have hge : 2 ≤ d * negPellFundY d ^ 2 :=
    calc 2 = 2 * 1 := by simp
      _ ≤ d * negPellFundY d ^ 2 := Nat.mul_le_mul (by omega) (Nat.succ_le_of_lt (pow_pos hY _))
  refine ⟨Nat.pos_of_ne_zero ?_, hY, hnorm⟩
  intro hX
  simp [hX] at hnorm
  omega

/-- Both negative Pell sequences are nonnegative. -/
private theorem nonneg (d n : ℕ) : 0 ≤ negPellF d n ∧ 0 ≤ negPellG d n := by
  induction n with
  | zero => simp [negPellF_zero_negPellG_zero]
  | succ n ih =>
    obtain ⟨hF, hG⟩ := negPell_succ d n
    rw [hF, hG]
    refine ⟨?_, ?_⟩
    · exact add_nonneg (mul_nonneg ih.1 (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ih.2) (Nat.cast_nonneg _))
    · exact add_nonneg (mul_nonneg ih.1 (Nat.cast_nonneg _))
        (mul_nonneg ih.2 (Nat.cast_nonneg _))

/-- The second coordinates are strictly increasing. -/
private theorem G_mono {d : ℕ} (hX : 0 < negPellFundX d)
    (hY : 0 < negPellFundY d) : StrictMono (negPellG d) := by
  have hpos (n : ℕ) : 0 < negPellF d n ∧ 0 ≤ negPellG d n := by
    induction n with
    | zero => simp [negPellF_zero_negPellG_zero]
    | succ n ih =>
      rw [(negPell_succ d n).1, (negPell_succ d n).2]
      obtain ⟨_, _⟩ := ih
      constructor <;> positivity
  apply strictMono_nat_of_lt_succ
  intro n
  rw [(negPell_succ d n).2]
  have hX' : (1 : ℤ) ≤ negPellFundX d := by exact_mod_cast hX
  have hmul := mul_le_mul_of_nonneg_left hX' (hpos n).2
  rw [mul_one] at hmul
  exact hmul.trans_lt (lt_add_of_pos_left _ (mul_pos (hpos n).1 (by exact_mod_cast hY)))

/-- The second coordinates are positive past index zero. -/
private theorem G_ge_one {d : ℕ} (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) {n : ℕ} (hn : 0 < n) :
    1 ≤ negPellG d n := by
  obtain ⟨hX, hY, -⟩ := fund hd hneg
  have hlt := (G_mono hX hY) hn
  rw [(negPellF_zero_negPellG_zero d).2] at hlt
  omega

/-- The first coordinates are positive. -/
private theorem F_ge_one {d : ℕ} (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (n : ℕ) : 1 ≤ negPellF d n := by
  have hnn := (nonneg d n).1
  have hnorm := negPell_norm_of_solvable d hneg n
  have hne : negPellF d n ≠ 0 := by
    intro hz
    rw [hz] at hnorm
    rcases neg_one_pow_eq_or ℤ n with hsgn | hsgn <;> rw [hsgn] at hnorm
    · have hnn2 : (0 : ℤ) ≤ (d : ℤ) * negPellG d n ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      linarith
    · have heq : (d : ℤ) * negPellG d n ^ 2 = 1 := by linarith
      have hdvd : (d : ℤ) ∣ 1 := ⟨negPellG d n ^ 2, heq.symm⟩
      have hdvdN : d ∣ 1 := by exact_mod_cast hdvd
      have hle := Nat.le_of_dvd zero_lt_one hdvdN
      omega
  omega

/-- The first coordinates increase past index zero. -/
private theorem F_step {d : ℕ} (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) {n : ℕ} (hn : 1 ≤ n) :
    negPellF d n < negPellF d (n + 1) := by
  obtain ⟨hX, hY, -⟩ := fund hd hneg
  obtain ⟨hF, -⟩ := negPell_succ d n
  have hX1 : (1 : ℤ) ≤ negPellFundX d := by exact_mod_cast hX
  have hY1 : (1 : ℤ) ≤ negPellFundY d := by exact_mod_cast hY
  have hd2 : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have hg : (1 : ℤ) ≤ negPellG d n := G_ge_one hd hneg (by omega)
  have hf : (1 : ℤ) ≤ negPellF d n := F_ge_one hd hneg n
  have e1 : negPellF d n ≤ negPellF d n * negPellFundX d := by
    calc negPellF d n = negPellF d n * 1 := (mul_one _).symm
      _ ≤ negPellF d n * negPellFundX d := mul_le_mul_of_nonneg_left hX1 (by linarith)
  have e2 : (2 : ℤ) ≤ (d : ℤ) * negPellG d n * negPellFundY d := by
    have hdg : (2 : ℤ) * 1 ≤ (d : ℤ) * negPellG d n :=
      mul_le_mul hd2 hg zero_le_one (Nat.cast_nonneg _)
    have hall : (2 : ℤ) * 1 * 1 ≤ (d : ℤ) * negPellG d n * negPellFundY d :=
      mul_le_mul hdg hY1 zero_le_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    simpa using hall
  rw [hF]
  linarith

/-- The first coordinates are strictly increasing from index one on. -/
private theorem F_mono {d : ℕ} (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a < b) : negPellF d a < negPellF d b := by
  have step : ∀ n : ℕ, 1 ≤ n → negPellF d n < negPellF d (n + 1) :=
    fun n hn1 => F_step hd hneg hn1
  have aux : ∀ k : ℕ, negPellF d a < negPellF d (a + (k + 1)) := by
    intro k
    induction k with
    | zero =>
      have h1 : a + (0 + 1) = a + 1 := by omega
      rw [h1]
      exact step a ha
    | succ k ih =>
      have h1 : a + (k + 1 + 1) = (a + (k + 1)) + 1 := by omega
      rw [h1]
      exact lt_trans ih (step (a + (k + 1)) (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hab)
  have hc : 1 ≤ k := by omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hc
  have hj' : k = j + 1 := by omega
  rw [hj']
  exact aux j

/-- The first coordinate is one only for `d = 2` and `n = 1`. -/
private theorem F_eq_one {d n : ℕ} (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (hn : 0 < n)
    (h1 : negPellF d n = 1) : d = 2 ∧ n = 1 := by
  have hnorm := negPell_norm_of_solvable d hneg n
  rw [h1] at hnorm
  have hg := G_ge_one hd hneg hn
  rcases neg_one_pow_eq_or ℤ n with hsgn | hsgn <;> rw [hsgn] at hnorm
  · have hgpos : (0 : ℤ) < negPellG d n := by linarith
    have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (lt_trans zero_lt_one hd)
    have hpos : (0 : ℤ) < (d : ℤ) * negPellG d n ^ 2 := mul_pos hdpos (pow_pos hgpos 2)
    linarith
  · have heq : (d : ℤ) * negPellG d n ^ 2 = 2 := by linarith
    have hdvd : (d : ℤ) ∣ 2 := ⟨negPellG d n ^ 2, heq.symm⟩
    have hdvdN : d ∣ 2 := by exact_mod_cast hdvd
    have hd2 : d = 2 := by
      have h12 := (Nat.dvd_prime Nat.prime_two).mp hdvdN
      omega
    subst hd2
    have hgsq : negPellG 2 n ^ 2 = 1 := by omega
    have hg1 : negPellG 2 n = 1 := by
      have hle : negPellG 2 n ≤ 1 := by nlinarith [hgsq, hg, sq_nonneg (negPellG 2 n - 1)]
      linarith
    have hfg : negPellF 2 n = negPellG 2 n := by rw [h1, hg1]
    exact (negPellG_le_negPellF 2 hd hneg n).2.mp hfg

/-- A signed power can be cancelled from a divisibility. -/
private theorem cancel_unit {d n : ℕ} (k : ℕ) {x : ℤ}
    (h : negPellF d n ∣ (-(-1 : ℤ) ^ n) ^ k * x) : negPellF d n ∣ x :=
  ((isUnit_one.neg.pow n).neg.pow k).dvd_mul_left.mp h

/-- The first coordinate is coprime to `d` times the second. -/
private theorem coprime {d : ℕ} (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (n : ℕ) (hn : 0 < n) :
    IsCoprime (negPellF d n) ((d : ℤ) * negPellG d n) := by
  have h := negPell_gcd_eq_one d hd hneg n hn
  have hc1 : IsCoprime (negPellF d n) (d : ℤ) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr h.1).symm
  have hc2 : IsCoprime (negPellF d n) (negPellG d n) :=
    Int.isCoprime_iff_gcd_eq_one.mpr h.2
  exact hc1.mul_right hc2

/-- Coordinates at even multiples, modulo the first coordinate. -/
private theorem even_mul {d : ℕ} (n : ℕ)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (k : ℕ) :
    negPellF d n ∣ negPellG d (n * (2 * k)) ∧
      negPellF d n ∣ negPellF d (n * (2 * k)) - (-(-1 : ℤ) ^ n) ^ k := by
  induction k with
  | zero =>
    have hz : n * (2 * 0) = 0 := by ring
    rw [hz]
    simp
  | succ k ih =>
    obtain ⟨ihg, ihf⟩ := ih
    have heq : n * (2 * (k + 1)) = n * (2 * k) + 2 * n := by ring
    have hadd := negPell_add d (n * (2 * k)) (2 * n)
    have h2n : 2 * n = n + n := two_mul n
    have hdoub := negPell_add d n n
    rw [← h2n] at hdoub
    have hgb : negPellG d (2 * n) = 2 * negPellF d n * negPellG d n := by
      rw [hdoub.2]
      ring
    have hfb : negPellF d (2 * n) = negPellF d n ^ 2 + (d : ℤ) * negPellG d n ^ 2 := by
      rw [hdoub.1]
      ring
    have hnorm := negPell_norm_of_solvable d hneg n
    have hfu : negPellF d n ∣ negPellF d (2 * n) - -(-1 : ℤ) ^ n := by
      rw [hfb]
      have heq2 : negPellF d n ^ 2 + (d : ℤ) * negPellG d n ^ 2 - -(-1 : ℤ) ^ n
          = negPellF d n * (2 * negPellF d n) := by
        linear_combination -hnorm
      rw [heq2]
      exact dvd_mul_right _ _
    rw [heq, hadd.1, hadd.2]
    refine ⟨?_, ?_⟩
    · rw [hgb]
      exact dvd_add (dvd_mul_of_dvd_right ⟨2 * negPellG d n, by ring⟩ _)
        (dvd_mul_of_dvd_left ihg _)
    · have hdecomp : negPellF d (n * (2 * k)) * negPellF d (2 * n) +
            (d : ℤ) * negPellG d (n * (2 * k)) * negPellG d (2 * n) -
            (-(-1 : ℤ) ^ n) ^ (k + 1)
          = negPellF d (n * (2 * k)) * (negPellF d (2 * n) - -(-1 : ℤ) ^ n) +
            -(-1 : ℤ) ^ n * (negPellF d (n * (2 * k)) - (-(-1 : ℤ) ^ n) ^ k) +
            (d : ℤ) * negPellG d (n * (2 * k)) * negPellG d (2 * n) := by
        rw [pow_succ']
        ring
      rw [hdecomp]
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_right hfu _) (dvd_mul_of_dvd_right ihf _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ihg _) _)

/-- First coordinates at odd multiples are divisible; second coordinates reduce. -/
private theorem odd_mul {d : ℕ} (n : ℕ)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (k : ℕ) :
    negPellF d n ∣ negPellF d (n * (2 * k + 1)) ∧
      negPellF d n ∣ negPellG d (n * (2 * k + 1)) - (-(-1 : ℤ) ^ n) ^ k * negPellG d n := by
  obtain ⟨ihg, ihf⟩ := even_mul n hneg k
  have heq : n * (2 * k + 1) = n * (2 * k) + n := by ring
  have hadd := negPell_add d (n * (2 * k)) n
  rw [heq, hadd.1, hadd.2]
  refine ⟨?_, ?_⟩
  · exact dvd_add (dvd_mul_left _ _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ihg _) _)
  · have hdecomp : negPellF d (n * (2 * k)) * negPellG d n +
          negPellG d (n * (2 * k)) * negPellF d n - (-(-1 : ℤ) ^ n) ^ k * negPellG d n
        = (negPellF d (n * (2 * k)) - (-(-1 : ℤ) ^ n) ^ k) * negPellG d n +
          negPellG d (n * (2 * k)) * negPellF d n := by
      ring
    rw [hdecomp]
    exact dvd_add (dvd_mul_of_dvd_left ihf _) (dvd_mul_of_dvd_left ihg _)

/-- Divisibility forces the `d = 2`, `n = 1` case or an odd quotient. -/
private theorem forward {d m n : ℕ} (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (hn : 0 < n)
    (hdiv : negPellF d n ∣ negPellF d m) :
    (d = 2 ∧ n = 1) ∨ (n ∣ m ∧ Odd (m / n)) := by
  by_cases h21 : d = 2 ∧ n = 1
  · exact Or.inl h21
  · right
    have hF2 : 2 ≤ negPellF d n := by
      have h1 := F_ge_one hd hneg n
      have hne : negPellF d n ≠ 1 := fun h => h21 (F_eq_one hd hneg hn h)
      omega
    have hmod : m % n < n := Nat.mod_lt m hn
    have hsplit : n * (m / n) + m % n = m := Nat.div_add_mod m n
    have hadd := negPell_add d (n * (m / n)) (m % n)
    rw [hsplit] at hadd
    rcases Nat.even_or_odd (m / n) with hqeven | hqodd
    · obtain ⟨k, hk⟩ := hqeven
      have hqk : n * (m / n) = n * (2 * k) := by rw [hk]; ring
      rw [hqk] at hadd
      obtain ⟨ihg, ihf⟩ := even_mul n hneg k
      have h2 : negPellF d n ∣ (d : ℤ) * negPellG d (n * (2 * k)) * negPellG d (m % n) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ihg _) _
      have h3 : negPellF d n ∣ negPellF d (n * (2 * k)) * negPellF d (m % n) := by
        have hsub := dvd_sub hdiv h2
        rwa [hadd.1, add_sub_cancel_right] at hsub
      have h4 : negPellF d n ∣ (-(-1 : ℤ) ^ n) ^ k * negPellF d (m % n) := by
        have hsub := dvd_sub h3 (dvd_mul_of_dvd_left ihf (negPellF d (m % n)))
        have he : negPellF d (n * (2 * k)) * negPellF d (m % n) -
              (negPellF d (n * (2 * k)) - (-(-1 : ℤ) ^ n) ^ k) * negPellF d (m % n)
            = (-(-1 : ℤ) ^ n) ^ k * negPellF d (m % n) := by
          ring
        rwa [he] at hsub
      have h5 : negPellF d n ∣ negPellF d (m % n) := cancel_unit k h4
      rcases Nat.eq_zero_or_pos (m % n) with hr0 | hrpos
      · rw [hr0, (negPellF_zero_negPellG_zero d).1] at h5
        have hF1 := Int.eq_one_of_dvd_one (by linarith [F_ge_one hd hneg n]) h5
        omega
      · have hlt := F_mono hd hneg hrpos hmod
        have hle := Int.le_of_dvd (by linarith [F_ge_one hd hneg (m % n)]) h5
        omega
    · obtain ⟨k, hk⟩ := hqodd
      have hqk : n * (m / n) = n * (2 * k + 1) := by rw [hk]
      rw [hqk] at hadd
      obtain ⟨iof, iog⟩ := odd_mul n hneg k
      have h2 : negPellF d n ∣ negPellF d (n * (2 * k + 1)) * negPellF d (m % n) :=
        dvd_mul_of_dvd_left iof _
      have h3 : negPellF d n ∣ (d : ℤ) * negPellG d (n * (2 * k + 1)) * negPellG d (m % n) := by
        have hsub := dvd_sub hdiv h2
        rwa [hadd.1, add_sub_cancel_left] at hsub
      have h4 : negPellF d n ∣ (-(-1 : ℤ) ^ n) ^ k *
          ((d : ℤ) * negPellG d n * negPellG d (m % n)) := by
        have hsub := dvd_sub h3
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right iog (d : ℤ)) (negPellG d (m % n)))
        have he : (d : ℤ) * negPellG d (n * (2 * k + 1)) * negPellG d (m % n) -
              (d : ℤ) * (negPellG d (n * (2 * k + 1)) - (-(-1 : ℤ) ^ n) ^ k * negPellG d n) *
                negPellG d (m % n)
            = (-(-1 : ℤ) ^ n) ^ k * ((d : ℤ) * negPellG d n * negPellG d (m % n)) := by
          ring
        rwa [he] at hsub
      have h5 : negPellF d n ∣ (d : ℤ) * negPellG d n * negPellG d (m % n) :=
        cancel_unit k h4
      have h6 : negPellF d n ∣ negPellG d (m % n) :=
        (coprime hd hneg n hn).dvd_of_dvd_mul_left h5
      rcases Nat.eq_zero_or_pos (m % n) with hr0 | hrpos
      · rw [hr0] at hsplit
        refine ⟨⟨m / n, ?_⟩, ⟨k, hk⟩⟩
        omega
      · have hgr1 := G_ge_one hd hneg hrpos
        have hgle := (negPellG_le_negPellF d hd hneg (m % n)).1
        have hflt := F_mono hd hneg hrpos hmod
        have hle := Int.le_of_dvd (by linarith) h6
        omega

end negPellF_dvd_iff

-- The divisibility holds without the hypothesis `n ≤ m`, which is kept to match the source.
set_option linter.unusedVariables false in
/-- **Divisibility between terms of the negative Pell sequence.** Let $d > 1$ be a natural
number such that $x^2 - dy^2 = -1$ has an integral solution, let $(X, Y)$ be the solution of
$x^2 - dy^2 = -1$ in natural numbers with the least positive $Y$, and for each $n$ let $f_n$ and
$g_n$ be the integers with $(X + Y\sqrt d)^n = f_n + g_n \sqrt d$. For natural numbers
$0 < n \le m$, $f_n$ divides $f_m$ if and only if either $d = 2$ and $n = 1$, or $n$ divides $m$
and $m / n$ is odd.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 11(c) (`integers-2024-A111-thm-11`). -/
public theorem negPellF_dvd_iff (d : ℕ) (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (m n : ℕ) (hn : 0 < n) (hnm : n ≤ m) :
    negPellF d n ∣ negPellF d m ↔ (d = 2 ∧ n = 1) ∨ (n ∣ m ∧ Odd (m / n)) := by
  refine ⟨negPellF_dvd_iff.forward hd hneg hn, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨hdvd, hodd⟩)
  · rw [negPellF_two_one.1]
    exact one_dvd _
  · obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left _ hn] at hodd
    obtain ⟨k, hk⟩ := hodd
    rw [hk]
    exact (negPellF_dvd_iff.odd_mul n hneg k).1

end

end MetaMathlibExt
