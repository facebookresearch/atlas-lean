/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
import MathlibExt.NumberTheory.Recurrences.CohnSquareFibonacci
import Mathlib.Tactic

/-!
# Fibonacci numbers that are five times a square

## References

* P. Mandal, [*Characterization of Square Values and Power Sums of Consecutive Lucas Numbers*](https://arxiv.org/pdf/2409.10152v2#page=5),
  Lemma 3.3, p. 5.
-/

namespace Nat

-- Advance both coordinates by one block of k+1 indices five times.
-- Writing a = F_k and b = F_{k+1}, the residual factor is a^4 modulo b.
private theorem five_blocks (k : ℕ) : ∃ q : ℕ,
    fib (5 * (k + 1)) = 5 * (fib (k + 1) * q) ∧ (fib (k + 1)).Coprime q := by
  let a := fib k
  let b := fib (k + 1)
  let step (p : ℕ × ℕ) : ℕ × ℕ := (p.1 * a + p.2 * b, p.1 * b + p.2 * (a + b))
  have E (j : ℕ) : (fib (j * (k + 1)), fib (j * (k + 1) + 1)) = step^[j] (0, 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← ih, Nat.succ_mul]
      apply Prod.ext
      · exact fib_add (j * (k + 1)) k
      · change fib (j * (k + 1) + (k + 1) + 1) = _
        rw [fib_add (j * (k + 1)) (k + 1), fib_add_two (n := k)]
  let v := 2 * a ^ 3 + 4 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3
  refine ⟨a ^ 4 + v * b, ?_, (Nat.coprime_add_mul_right_right ..).mpr ?_⟩
  · have e := congrArg Prod.fst (E 5)
    change fib (5 * (k + 1)) = (step (step (step (step (step (0, 1)))))).1 at e
    rw [e]; dsimp [step, v, a, b]; ring
  · exact (fib_coprime_fib_succ k).symm.pow_right 4

/-- **Fibonacci numbers equal to five times a square.** For nonnegative $n$ and $x$, the equality
$F_n=5x^2$ holds precisely when $(n,x)=(0,0)$ or $(5,1)$.

Source: P. Mandal, [*Characterization of Square Values and Power Sums of Consecutive Lucas
Numbers*](https://arxiv.org/pdf/2409.10152v2#page=5), Lemma 3.3, p. 5. The lemma gives the nonzero
Fibonacci term; the extension to index zero, adding $(0,0)$, is derived here. -/
public theorem fib_eq_five_mul_sq_iff (n x : ℕ) :
    fib n = 5 * x ^ 2 ↔ (n, x) = (0, 0) ∨ (n, x) = (5, 1) := by
  constructor
  · intro h
    have hd : 5 ∣ n := by
      have E := fib_gcd 5 n
      have hd : 5 ∣ fib n := ⟨_, h⟩
      rw [show fib 5 = 5 by decide, Nat.gcd_eq_left hd] at E
      rcases (Nat.dvd_prime Nat.prime_five).mp (Nat.gcd_dvd_left 5 n) with H | H
      · simp [H] at E
      · exact H ▸ Nat.gcd_dvd_right 5 n
    obtain ⟨k, rfl⟩ := hd
    rcases k with _ | k
    · left; norm_num at h ⊢; omega
    obtain ⟨q, hq, hc⟩ := five_blocks k
    have e := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (hq.symm.trans h)
    obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) e
    rcases MetaMathlibExt.cohn_square_fibonacci (k + 1) w (by omega) hw with hk | hk | hk
    · have H : k = 0 := by omega
      subst k; right; norm_num at h ⊢; nlinarith
    · have H : k = 1 := by omega
      subst k
      have hf : fib (5 * (1 + 1)) = 55 := by decide
      rw [hf] at h
      have : x ≤ 3 := by nlinarith
      interval_cases x <;> omega
    · have H : k = 11 := by omega
      subst k
      have he := congrArg (Nat.cast : ℕ → ZMod 7) h
      rw [show fib (5 * (11 + 1)) = 1548008755920 by decide +kernel] at he
      push_cast at he
      exact ((show ∀ r : ZMod 7, 1548008755920 ≠ 5 * r ^ 2 by decide +kernel) x he).elim
  · rintro (H | H) <;> simp only [Prod.mk.injEq] at H <;> obtain ⟨rfl, rfl⟩ := H <;> decide

end Nat
