/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import Mathlib.Tactic

/-!
# Fibonacci–Lucas solutions of the Pell equations at discriminant five

## References

* B. Demirtürk and R. Keskin, [*Integer Solutions of Some Diophantine Equations via Fibonacci and Lucas Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL12/Demirturk/demirturk3.pdf#page=3),
  JIS 12 (2009), Article 09.8.7, Theorem 6 and Corollary 7, p. 3, and Theorem 31, p. 11.
-/

namespace MetaMathlibExt

private theorem advance (n : ℕ) :
    2 * Nat.fib (n + 1) = lucasNumber n + Nat.fib n ∧
    2 * lucasNumber (n + 1) = lucasNumber n + 5 * Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b =>
    have h₁ := lucasNumber_add_two n
    have h₂ := lucasNumber_add_two (n + 1)
    have h₃ := Nat.fib_add_two (n := n)
    have h₄ := Nat.fib_add_two (n := n + 1)
    change Nat.fib (n + 3) = _ at h₄
    change lucasNumber (n + 3) = _ at h₂
    change 2 * Nat.fib (n + 3) = _ ∧ 2 * lucasNumber (n + 3) = _
    constructor <;> omega

private theorem norm_pair (n : ℕ) :
    (lucasNumber n : ℤ) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 * (-1) ^ n := by
  have H := lucasV_sq_eq fibonacciLucasParams n
  rw [lucasV_fibonacciLucasParams, lucasU_fibonacciLucasParams] at H
  change (_ : ℤ) ^ 2 = (1 ^ 2 - 4 * -1) * _ ^ 2 + 4 * (-1) ^ n at H
  linarith

-- Multiplication by (√5−1)/2 sends (u,v) to ((5v−u)/2,(u−v)/2).
-- The norm changes sign, and the second coordinate decreases for v≥2.
private theorem descend (u v : ℕ) (h : (u : ℤ) ^ 2 - 5 * (v : ℤ) ^ 2 = 4 ∨
    (u : ℤ) ^ 2 - 5 * (v : ℤ) ^ 2 = -4) : ∃ n : ℕ, u = lucasNumber n ∧ v = Nat.fib n := by
  induction v using Nat.strong_induction_on generalizing u with
  | ind v ih =>
    by_cases hv : v ≤ 1
    · have hu : u ≤ 3 := by
        suffices H : (u : ℤ) ≤ 3 by omega
        interval_cases v <;> rcases h with h | h <;> norm_num at h <;> nlinarith
      interval_cases v <;> interval_cases u <;> norm_num at h
      all_goals first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ | exact ⟨2, rfl, rfl⟩
    have lo : v ≤ u := by rcases h with h | h <;> nlinarith
    have hi : u < 3 * v := by rcases h with h | h <;> nlinarith
    have par : (u : ℤ) % 2 = (v : ℤ) % 2 := by
      have := Int.sq_emod_two (u : ℤ)
      have := Int.sq_emod_two (v : ℤ)
      omega
    let a := (5 * v - u) / 2
    let b := (u - v) / 2
    have ea : 2 * (a : ℤ) = 5 * (v : ℤ) - u := by dsimp [a]; omega
    have eb : 2 * (b : ℤ) = (u : ℤ) - v := by dsimp [b]; omega
    have hn : (a : ℤ) ^ 2 - 5 * (b : ℤ) ^ 2 = -((u : ℤ) ^ 2 - 5 * (v : ℤ) ^ 2) := by
      nlinarith only [congrArg (fun t : ℤ ↦ t ^ 2) ea, congrArg (fun t : ℤ ↦ t ^ 2) eb]
    have H : (a : ℤ) ^ 2 - 5 * (b : ℤ) ^ 2 = 4 ∨ (a : ℤ) ^ 2 - 5 * (b : ℤ) ^ 2 = -4 := by omega
    obtain ⟨n, ha, hb⟩ := ih b (by omega) a H
    refine ⟨n + 1, ?_, ?_⟩ <;> have := advance n <;> omega

/-- **Fibonacci–Lucas parametrizations of the two Pell equations.** For nonnegative $u,v$,
$u^2-5v^2=4$ holds precisely for $(u,v)=(L_{2k},F_{2k})$, and $u^2-5v^2=-4$ holds precisely
for $(u,v)=(L_{2k+1},F_{2k+1})$. In both cases $k$ ranges over all natural numbers.

Source: B. Demirtürk and R. Keskin, [*Integer Solutions of Some Diophantine Equations via Fibonacci and Lucas Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL12/Demirturk/demirturk3.pdf#page=3),
Theorem 6 and Corollary 7, p. 3. -/
public theorem pell_five_four_fibonacci_lucas_iff (u v : ℕ) :
    ((u : ℤ) ^ 2 - 5 * (v : ℤ) ^ 2 = 4 ↔ ∃ k : ℕ, u = lucasNumber (2 * k) ∧ v = Nat.fib (2 * k)) ∧
    ((u : ℤ) ^ 2 - 5 * (v : ℤ) ^ 2 = -4 ↔
      ∃ k : ℕ, u = lucasNumber (2 * k + 1) ∧ v = Nat.fib (2 * k + 1)) := by
  constructor
  · constructor
    · intro h
      obtain ⟨n, rfl, rfl⟩ := descend _ _ (Or.inl h)
      have H := norm_pair n
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, by rw [hk, two_mul], by rw [hk, two_mul]⟩
      · rw [hk] at H h
        rw [pow_add, pow_mul] at H; norm_num at H; omega
    · rintro ⟨k, rfl, rfl⟩; simpa [pow_mul] using norm_pair (2 * k)
  · constructor
    · intro h
      obtain ⟨n, rfl, rfl⟩ := descend _ _ (Or.inr h)
      have H := norm_pair n
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul] at H h
        rw [pow_mul] at H; norm_num at H; omega
      · exact ⟨k, by rw [hk], by rw [hk]⟩
    · rintro ⟨k, rfl, rfl⟩; simpa [pow_add, pow_mul] using norm_pair (2 * k + 1)

/-- **Square test for Fibonacci membership.** A natural number $v$ is Fibonacci exactly when
at least one of the integers $5v^2+4$ and $5v^2-4$ is a square.

Source: B. Demirtürk and R. Keskin, [*Integer Solutions of Some Diophantine Equations via Fibonacci and Lucas Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL12/Demirturk/demirturk3.pdf#page=3),
Theorem 6, p. 3; the membership test is derived here by projecting onto the second coordinate. -/
public theorem fib_mem_iff_five_mul_sq_add_or_sub_four (v : ℕ) :
    (∃ n : ℕ, Nat.fib n = v) ↔ IsSquare (5 * (v : ℤ) ^ 2 + 4) ∨ IsSquare (5 * (v : ℤ) ^ 2 - 4) := by
  constructor
  · rintro ⟨n, rfl⟩
    have H := norm_pair n
    rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] at H
    · left; exact ⟨(lucasNumber n : ℤ), by nlinarith only [H]⟩
    · right; exact ⟨(lucasNumber n : ℤ), by nlinarith only [H]⟩
  · rintro (⟨x, h⟩ | ⟨x, h⟩) <;>
      have he : (x.natAbs : ℤ) ^ 2 = x * x := by rw [Int.natCast_natAbs, sq_abs, sq]
    · obtain ⟨n, _, hv⟩ := descend x.natAbs v (Or.inl (by linarith)); exact ⟨n, hv.symm⟩
    · obtain ⟨n, _, hv⟩ := descend x.natAbs v (Or.inr (by linarith)); exact ⟨n, hv.symm⟩

private theorem three_dvd_of_even_fib {n : ℕ} (h : 2 ∣ Nat.fib n) : 3 ∣ n := by
  have H := Nat.fib_gcd 3 n
  rw [show Nat.fib 3 = 2 by decide, Nat.gcd_eq_left h] at H
  rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 n) with E | E
  · simp [E] at H
  · exact E ▸ Nat.gcd_dvd_right 3 n

/-- **Unit-norm Pell pairs at discriminant five.** The nonnegative solutions of
$u^2-5v^2=1$ are precisely $(L_{6k}/2,F_{6k}/2)$; those of $u^2-5v^2=-1$ are precisely
$(L_{6k+3}/2,F_{6k+3}/2)$. In both cases $k$ ranges over all natural numbers, and the
coordinate equalities are stated after clearing the factor $2$.

Source: B. Demirtürk and R. Keskin, [*Integer Solutions of Some Diophantine Equations via Fibonacci and Lucas Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL12/Demirturk/demirturk3.pdf#page=11),
Theorem 31, p. 11. -/
public theorem pell_five_unit_fibonacci_lucas_iff (u v : ℕ) :
    ((u : ℤ) ^ 2 - 5 * (v : ℤ) ^ 2 = 1 ↔ ∃ k : ℕ,
      2 * u = lucasNumber (6 * k) ∧ 2 * v = Nat.fib (6 * k)) ∧
    ((u : ℤ) ^ 2 - 5 * (v : ℤ) ^ 2 = -1 ↔ ∃ k : ℕ,
      2 * u = lucasNumber (6 * k + 3) ∧ 2 * v = Nat.fib (6 * k + 3)) := by
  obtain ⟨hp, hm⟩ := pell_five_four_fibonacci_lucas_iff (2 * u) (2 * v)
  push_cast at hp hm
  constructor
  · constructor
    · intro h
      obtain ⟨j, hu, hv⟩ := hp.mp (by nlinarith only [h])
      have hd := three_dvd_of_even_fib (n := 2 * j) ⟨v, hv.symm⟩
      refine ⟨j / 3, ?_⟩
      rw [show 6 * (j / 3) = 2 * j by omega]; exact ⟨hu, hv⟩
    · rintro ⟨k, hu, hv⟩
      have e := hp.mpr ⟨3 * k, by simpa [← Nat.mul_assoc] using hu,
        by simpa [← Nat.mul_assoc] using hv⟩
      nlinarith only [e]
  · constructor
    · intro h
      obtain ⟨j, hu, hv⟩ := hm.mp (by nlinarith only [h])
      have hd := three_dvd_of_even_fib (n := 2 * j + 1) ⟨v, hv.symm⟩
      refine ⟨j / 3, ?_⟩
      rw [show 6 * (j / 3) + 3 = 2 * j + 1 by omega]; exact ⟨hu, hv⟩
    · rintro ⟨k, hu, hv⟩
      have e := hm.mpr ⟨3 * k + 1, by rwa [show 2 * (3 * k + 1) + 1 = 6 * k + 3 by omega],
        by rwa [show 2 * (3 * k + 1) + 1 = 6 * k + 3 by omega]⟩
      nlinarith only [e]

end MetaMathlibExt
