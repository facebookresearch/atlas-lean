/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CompletelyAdditiveHeight
import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile
import Mathlib.Tactic.IntervalCases

/-!
# The least integer at each Matula height

Let `H : ℕ → ℕ` be completely additive on the positive integers and satisfy
`H (nthPrimeOne i) = H i + 1` for every `i ≥ 1`. At each height `n > 1`, the least
positive integer of height `n` is a product of powers of `3` and `5`, given by
one of three formulas according to `n % 3`.

## References

* Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds, and
  Inverse Growth*, INTEGERS 26 (2026), Article A116, pp. 1–45, Proposition 6 (pp. 16–18)
  and Lemma 2 (p. 16).
* I. Gutman and A. Ivić, *On Matula numbers*, Discrete Mathematics 150 (1996), 131–142,
  Theorem 6 (the original extremal result, proved using rooted trees).
-/

namespace MetaMathlibExt

-- Extend the residue formula at heights zero and one for the induction.
private def matulaMinCandidate (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 2
  else if n % 3 = 2 then 3 * 5 ^ ((n - 2) / 3)
  else if n % 3 = 0 then 5 ^ (n / 3) else 9 * 5 ^ ((n - 4) / 3)

private lemma matulaMinCandidate_add_three {n : ℕ} (hn : 2 ≤ n) :
    matulaMinCandidate (n + 3) = 5 * matulaMinCandidate n := by
  simp only [matulaMinCandidate, show n + 3 ≠ 0 by omega, show n + 3 ≠ 1 by omega,
    show n ≠ 0 by omega, show n ≠ 1 by omega, ite_false, show (n + 3) % 3 = n % 3 by omega]
  split_ifs
  · rw [show (n + 3 - 2) / 3 = (n - 2) / 3 + 1 by omega, pow_succ]
    ac_rfl
  · rw [show (n + 3) / 3 = n / 3 + 1 by omega, pow_succ, mul_comm]
  · rw [show (n + 3 - 4) / 3 = (n - 4) / 3 + 1 by omega, pow_succ]
    ac_rfl

-- Removing three from a summand at least five scales both sides by the same factor.
private lemma matulaMinCandidate_add_le_mul (a b : ℕ) :
    matulaMinCandidate (a + b) ≤ matulaMinCandidate a * matulaMinCandidate b := by
  suffices ∀ s a b : ℕ, a + b = s →
      matulaMinCandidate (a + b) ≤ matulaMinCandidate a * matulaMinCandidate b from
    this (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs
    by_cases ha : 5 ≤ a
    · obtain ⟨k, rfl⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
      rw [show k + 3 + b = (k + b) + 3 by omega,
        matulaMinCandidate_add_three (by omega), matulaMinCandidate_add_three (by omega)]
      simpa only [mul_assoc] using Nat.mul_le_mul_left 5 (ih (k + b) (by omega) k b rfl)
    by_cases hb : 5 ≤ b
    · obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
      rw [← add_assoc, matulaMinCandidate_add_three (by omega),
        matulaMinCandidate_add_three (by omega), mul_left_comm (matulaMinCandidate a)]
      exact Nat.mul_le_mul_left 5 (ih (a + k) (by omega) a k rfl)
    interval_cases a <;> interval_cases b <;> decide

private lemma matulaMinCandidate_le {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) (h₂ : H 2 = 1) (h₃ : H 3 = 2)
    (h₅ : H 5 = 3) (m : ℕ) (hm : 0 < m) : matulaMinCandidate (H m) ≤ m := by
  have h₄ : H 4 = 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, hH 2 2 (by decide) (by decide), h₂]
  have hsmall (i : ℕ) (hi : 1 ≤ i) (hi₆ : i < 6) :
      matulaMinCandidate (H (nthPrimeOne i)) ≤ nthPrimeOne i := by
    obtain ⟨hp₁, hp₂, hp₃⟩ := nthPrimeOne_one_two_three
    have hp₄ : nthPrimeOne 4 = 7 := nthPrimeOne_count 7 (by decide)
    have hp₅ : nthPrimeOne 5 = 11 := nthPrimeOne_count 11 (by decide)
    rw [hM i hi]
    interval_cases i <;> simp only [hH.map_one, h₂, h₃, h₄, h₅, hp₁, hp₂, hp₃, hp₄, hp₅] <;>
      decide
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm₁ : m = 1
    · subst m
      rw [hH.map_one]
      decide
    by_cases hp : m.Prime
    · let i := Nat.count Nat.Prime m + 1
      have hi : 1 ≤ i := Nat.succ_pos _
      have hpi : nthPrimeOne i = m := nthPrimeOne_count m hp
      rw [← hpi]
      by_cases hi₆ : 6 ≤ i
      · have hbound := two_mul_lt_nthPrimeOne hi₆
        have him : i < m := by omega
        rw [hM i hi]
        calc
          matulaMinCandidate (H i + 1) ≤ matulaMinCandidate (H i) * 2 :=
            matulaMinCandidate_add_le_mul (H i) 1
          _ ≤ i * 2 := Nat.mul_le_mul_right 2 (ih i him hi)
          _ ≤ nthPrimeOne i := by omega
      · exact hsmall i hi (by omega)
    · obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have ha₀ : 0 < a := Nat.pos_of_mul_pos_right hm
      have hb₀ : 0 < b := Nat.pos_of_mul_pos_left hm
      rw [hH a b ha₀ hb₀]
      exact (matulaMinCandidate_add_le_mul (H a) (H b)).trans
        (Nat.mul_le_mul (ih a ha ha₀) (ih b hb hb₀))

private lemma matulaMinCandidate_mem {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (h₂ : H 2 = 1) (h₃ : H 3 = 2) (h₅ : H 5 = 3) (n : ℕ) :
    0 < matulaMinCandidate n ∧ H (matulaMinCandidate n) = n := by
  have h₉ : H 9 = 4 := by
    rw [show (9 : ℕ) = 3 * 3 from rfl, hH 3 3 (by decide) (by decide), h₃]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 5
    · interval_cases n
      · exact ⟨by decide, hH.map_one⟩
      · exact ⟨by decide, h₂⟩
      · exact ⟨by decide, h₃⟩
      · exact ⟨by decide, h₅⟩
      · exact ⟨by decide, h₉⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      obtain ⟨hk₀, hk⟩ := ih k (by omega)
      rw [matulaMinCandidate_add_three (by omega)]
      exact ⟨by positivity, by rw [hH 5 _ (by decide) hk₀, h₅, hk, add_comm]⟩

/-- **Smallest number at a given Matula height.** Write $p_i$ for the $i$-th prime, indexed from
one ($p_1 = 2$), and let $H$ be a function from the natural numbers to themselves that is
completely additive on the positive integers and satisfies $H(p_i) = H(i) + 1$ for every $i \ge 1$
(Matula's height function). Then for every $n > 1$ the smallest positive integer $m$ with
$H(m) = n$ is $3 \cdot 5^{(n-2)/3}$ if $n \equiv 2 \pmod 3$, $5^{n/3}$ if $n \equiv 0 \pmod 3$, and
$9 \cdot 5^{(n-4)/3}$ if $n \equiv 1 \pmod 3$.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Proposition 6
(`integers-2026-A116-prop-6`). -/
public theorem matula_isLeast_level {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) {n : ℕ} (hn : 1 < n) :
    IsLeast {m : ℕ | 0 < m ∧ H m = n}
      (if n % 3 = 2 then 3 * 5 ^ ((n - 2) / 3)
        else if n % 3 = 0 then 5 ^ (n / 3) else 9 * 5 ^ ((n - 4) / 3)) := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := nthPrimeOne_one_two_three
  have h₂ : H 2 = 1 := by simpa only [hp₁, hH.map_one] using hM 1 (by decide)
  have h₃ : H 3 = 2 := by simpa only [hp₂, h₂] using hM 2 (by decide)
  have h₅ : H 5 = 3 := by simpa only [hp₃, h₃] using hM 3 (by decide)
  have hleast : IsLeast {m : ℕ | 0 < m ∧ H m = n} (matulaMinCandidate n) := by
    refine ⟨matulaMinCandidate_mem hH h₂ h₃ h₅ n, ?_⟩
    intro m hm
    rw [← hm.2]
    exact matulaMinCandidate_le hH hM h₂ h₃ h₅ m hm.1
  simpa only [matulaMinCandidate, show n ≠ 0 by omega, show n ≠ 1 by omega, ite_false]
    using hleast

end MetaMathlibExt
