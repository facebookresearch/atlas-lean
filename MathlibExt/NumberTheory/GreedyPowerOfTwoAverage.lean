/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# The greedy sequence with power-of-two averages

Induct on successive even and odd indices, tracking the prefix sums and both
formulas for the previous entries. At an even step the smaller positive candidate
is the preceding odd entry, so it is excluded by the distinctness condition.
At an odd step all preceding even entries have an odd divisor larger than one.

## References

* S. Fried, *Proofs of Several Conjectures From the OEIS*, J. Integer Seq. 28
  (2025), Article 25.4.3, Theorem 9.
-/

namespace MathlibExt.NumberTheory.OeisConjecturesWanted

private def admissible (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ (∀ i ∈ Finset.Icc 1 (n - 1), a i ≠ x) ∧
    ∃ ℓ : ℕ, (∑ i ∈ Finset.Icc 1 (n - 1), a i) + x = n * 2 ^ ℓ}

private theorem mul_pow_le_after_doubling {x y j k : ℕ} (hxy : x ≤ 2 * y) (hjk : j + 1 ≤ k) :
    x * 2 ^ j ≤ y * 2 ^ k := by
  calc
    x * 2 ^ j ≤ (2 * y) * 2 ^ j := Nat.mul_le_mul_right _ hxy
    _ = y * 2 ^ (j + 1) := by rw [pow_succ]; ring
    _ ≤ y * 2 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hjk)

private theorem even_entry_ne_pow {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (2 * j + 1) * 2 ^ (j - 1) ≠ 2 ^ k := by
  intro h
  have hd : 2 * j + 1 ∣ (2 : ℕ) ^ k := ⟨2 ^ (j - 1), h.symm⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases i with
  | zero => simp at hi; omega
  | succ i => rw [pow_succ] at hi; omega

private theorem greedy_pair (a : ℕ → ℕ) (h1 : a 1 = 1)
    (hgreedy : ∀ n, 2 ≤ n → IsLeast (admissible a n) (a n)) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 (2 * k + 1), a i) = (2 * k + 1) * 2 ^ k ∧
    (∀ j ≤ k, a (2 * j + 1) = 2 ^ j) ∧
    (∀ j, 1 ≤ j → j ≤ k → a (2 * j) = (2 * j + 1) * 2 ^ (j - 1)) := by
  induction k with
  | zero =>
    refine ⟨by simp [h1], ?_, ?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst j
      simpa using h1
    · intro j hj hj0
      omega
  | succ k ih =>
    obtain ⟨hsum, hodd, heven⟩ := ih
    -- The power `2 ^ k` would repeat the preceding odd entry at the even step.
    have hp : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
    have heIndex : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    have heSum : (∑ i ∈ Finset.Icc 1 (2 * k + 1), a i) + (2 * k + 3) * 2 ^ k =
        (2 * k + 2) * 2 ^ (k + 1) := by
      rw [hsum, pow_succ]
      ring
    have heFresh : ∀ i ∈ Finset.Icc 1 (2 * k + 1), a i ≠ (2 * k + 3) * 2 ^ k := by
      intro i hi
      obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hi
      let j := i / 2
      apply ne_of_lt
      by_cases hmod : i % 2 = 0
      · have hi' : i = 2 * j := by dsimp [j]; omega
        have hjl : 1 ≤ j := by omega
        have hju : j ≤ k := by omega
        calc
          a i = (2 * j + 1) * 2 ^ (j - 1) := by rw [hi', heven j hjl hju]
          _ ≤ (2 * j + 1) * 2 ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ < (2 * k + 3) * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) hp
      · have hi' : i = 2 * j + 1 := by dsimp [j]; omega
        calc
          a i = 2 ^ j := by rw [hi', hodd j (by omega)]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          _ < (2 * k + 3) * 2 ^ k := by
            simpa only [one_mul] using (Nat.mul_lt_mul_of_pos_right (by omega : 1 < 2 * k + 3) hp)
    have heCandidate : (2 * k + 3) * 2 ^ k ∈ admissible a (2 * k + 2) := by
      unfold admissible
      rw [Set.mem_ofPred_eq, heIndex]
      exact ⟨Nat.mul_pos (by omega) hp, heFresh, k + 1, heSum⟩
    have heNext : a (2 * k + 2) = (2 * k + 3) * 2 ^ k := by
      have least := hgreedy (2 * k + 2) (by omega)
      refine le_antisymm (least.2 heCandidate) ?_
      obtain ⟨ha, hdistinct, ℓ, hℓ⟩ := least.1
      rw [heIndex, hsum] at hℓ
      have hℓlarge : k + 1 ≤ ℓ := by
        by_contra! hsmall
        rcases lt_or_eq_of_le (show ℓ ≤ k by omega) with hlt | heqExp
        · have hle : (2 * k + 2) * 2 ^ ℓ ≤ (2 * k + 1) * 2 ^ k :=
            mul_pow_le_after_doubling (by omega) (by omega)
          omega
        · rw [heqExp] at hℓ
          have hs : (2 * k + 2) * 2 ^ k = (2 * k + 1) * 2 ^ k + 2 ^ k := by ring
          have heq : a (2 * k + 2) = 2 ^ k := by rw [hs] at hℓ; omega
          have hmem : 2 * k + 1 ∈ Finset.Icc 1 (2 * k + 2 - 1) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact hdistinct (2 * k + 1) hmem ((hodd k le_rfl).trans heq.symm)
      have hb : (2 * k + 2) * 2 ^ (k + 1) ≤ (2 * k + 2) * 2 ^ ℓ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hℓlarge)
      rw [← heSum, hsum, ← hℓ] at hb
      exact Nat.add_le_add_iff_left.mp hb
    have hePrefix : (∑ i ∈ Finset.Icc 1 (2 * k + 2), a i) = (2 * k + 2) * 2 ^ (k + 1) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * k + 1) + 1), heNext]
      exact heSum
    have heAll : ∀ j, 1 ≤ j → j ≤ k + 1 →
        a (2 * j) = (2 * j + 1) * 2 ^ (j - 1) := by
      intro j h1j hj
      rcases lt_or_eq_of_le hj with hj' | rfl
      · exact heven j h1j (by omega)
      · have hs : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hs]
        simpa using heNext
    -- At the odd step the previous even entries cannot be powers of two.
    have hoIndex : 2 * k + 3 - 1 = 2 * k + 2 := by omega
    have hoSum : (∑ i ∈ Finset.Icc 1 (2 * k + 2), a i) + 2 ^ (k + 1) =
        (2 * k + 3) * 2 ^ (k + 1) := by
      rw [hePrefix]
      ring
    have hoFresh : ∀ i ∈ Finset.Icc 1 (2 * k + 2), a i ≠ 2 ^ (k + 1) := by
      intro i hi
      obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hi
      let j := i / 2
      by_cases hmod : i % 2 = 0
      · have hi' : i = 2 * j := by dsimp [j]; omega
        have hj : 1 ≤ j := by omega
        rw [hi', heAll j hj (by omega)]
        exact even_entry_ne_pow hj (k + 1)
      · have hi' : i = 2 * j + 1 := by dsimp [j]; omega
        rw [hi', hodd j (by omega)]
        exact ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hoCandidate : 2 ^ (k + 1) ∈ admissible a (2 * k + 3) := by
      unfold admissible
      rw [Set.mem_ofPred_eq, hoIndex]
      exact ⟨pow_pos (by decide) _, hoFresh, k + 1, hoSum⟩
    have hoNext : a (2 * k + 3) = 2 ^ (k + 1) := by
      have least := hgreedy (2 * k + 3) (by omega)
      refine le_antisymm (least.2 hoCandidate) ?_
      obtain ⟨ha, _, ℓ, hℓ⟩ := least.1
      rw [hoIndex, hePrefix] at hℓ
      have hℓlarge : k + 1 ≤ ℓ := by
        by_contra! hsmall
        have hle : (2 * k + 3) * 2 ^ ℓ ≤ (2 * k + 2) * 2 ^ (k + 1) :=
          mul_pow_le_after_doubling (by omega) (by omega)
        omega
      have hb : (2 * k + 3) * 2 ^ (k + 1) ≤ (2 * k + 3) * 2 ^ ℓ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hℓlarge)
      rw [← hoSum, hePrefix, ← hℓ] at hb
      exact Nat.add_le_add_iff_left.mp hb
    have hs : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    refine ⟨?_, ?_, heAll⟩
    · rw [hs, Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * k + 2) + 1), hoNext]
      exact hoSum
    · intro j hj
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact hodd j (by omega)
      · rw [hs]
        exact hoNext

/-- **Theorem 9** (corrected reading): let `a_1 = 1`
and, for `n ≥ 2`, let `a_n` be the least positive
integer distinct from `a_1, …, a_{n-1}` such that the
average of `a_1, …, a_n` is a power of `2`. Then
`a_n = (n + 1) 2^{n/2 - 1}` for even `n` and
`a_n = 2^{(n-1)/2}` for odd `n`. As printed the
condition reads "the average of `a_1, …, a_{n-1}`" and
omits distinctness, which gives `a_2 = 1 ≠ 3`; the
proof uses `s_n = n 2^ℓ` and "the distinctness
condition".

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Theorem 9. -/
public theorem greedy_powTwo_average (a : ℕ → ℕ) (h1 : a 1 = 1)
    (hgreedy : ∀ n, 2 ≤ n →
      IsLeast {x : ℕ | 0 < x ∧ (∀ i ∈ Finset.Icc 1 (n - 1), a i ≠ x) ∧
        ∃ ℓ : ℕ, (∑ i ∈ Finset.Icc 1 (n - 1), a i) + x = n * 2 ^ ℓ} (a n))
    (n : ℕ) (hn : 1 ≤ n) :
    a n = if Even n then (n + 1) * 2 ^ (n / 2 - 1) else 2 ^ ((n - 1) / 2) := by
  obtain ⟨_, hodd, heven⟩ := greedy_pair a h1 hgreedy (n / 2)
  by_cases hmod : n % 2 = 0
  · have he : Even n := ⟨n / 2, by omega⟩
    have hn' : n = 2 * (n / 2) := by omega
    calc
      a n = a (2 * (n / 2)) := congrArg a hn'
      _ = (2 * (n / 2) + 1) * 2 ^ (n / 2 - 1) := heven _ (by omega) le_rfl
      _ = _ := by simp [he, ← hn']
  · have he : ¬ Even n := by rintro ⟨j, hj⟩; omega
    have hn' : n = 2 * (n / 2) + 1 := by omega
    have hdiv : (n - 1) / 2 = n / 2 := by omega
    calc
      a n = a (2 * (n / 2) + 1) := congrArg a hn'
      _ = 2 ^ (n / 2) := hodd _ le_rfl
      _ = _ := by simp [he, hdiv]

end MathlibExt.NumberTheory.OeisConjecturesWanted
