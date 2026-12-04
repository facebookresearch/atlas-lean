/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedFibocatalanNumber
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import all MathlibExt.NumberTheory.Recurrences.FibonacciSumDivisibility
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Prime divisibility in complete rows of Fibonomial coefficients

Choose the first positive Fibonacci index divisible by a sufficiently large power of the prime.
The factorial quotient is integral; cancelling its denominator one Fibonacci factor at a time
then shows that every interior entry of this row must be divisible by the prime.
-/

namespace MetaMathlibExt

private theorem fib_multiple_exists (m : ℕ) (hm : 0 < m) : ∃ n > 0, m ∣ Nat.fib n := by
  let : NeZero m := ⟨hm.ne'⟩
  let step (v : ZMod m × ZMod m) := (v.2, v.1 + v.2)
  have hi : Function.Injective step := by
    rintro ⟨x, y⟩ ⟨z, w⟩ h
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    exact Prod.ext (add_right_cancel he) rfl
  obtain ⟨n, hn, h⟩ := hi.mem_periodicPts (0, 1)
  change (fun v : ZMod m × ZMod m => (v.2, v.1 + v.2))^[n] (0, 1) = (0, 1) at h
  rw [MathlibExt.NumberTheory.Recurrences.FibonacciSumDivisibilityWanted.iterate_fibStep] at h
  exact ⟨n, hn, (ZMod.natCast_eq_zero_iff ..).mp (congrArg Prod.fst h)⟩

private abbrev entry (a b : ℕ) : ℚ :=
  fibonacciFactorial (a + b) / (fibonacciFactorial a * fibonacciFactorial b)

private theorem integral_entry (a b : ℕ) : ∃ c : ℕ, (c : ℚ) = entry a b := by
  obtain ⟨c, _, hc⟩ := fibonacciFactorial_ratio_isPosInt_of_floor_le a b 0 (a + b) 0 (by
    intro d hd
    simp only [Nat.zero_div, Nat.add_zero]
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..))
  exact ⟨c, by simpa [entry, fibonacciFactorial_zero] using hc⟩

private theorem adjacent (k b : ℕ) :
    (Nat.fib (k + 1) : ℚ) * entry (k + 1) b = (Nat.fib (k + b + 1) : ℚ) * entry k b := by
  simp only [entry, show k + 1 + b = k + b + 1 by omega, fibonacciFactorial]
  field_simp [fibonacciFactorial_ne, show (Nat.fib (k+1) : ℚ) ≠ 0 by
    exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos k)).ne']

/-- **Primes divide all inner Fibonomial coefficients of infinitely many rows.** Let $F_n$ be
the Fibonacci numbers and $F_n! = F_1 F_2 \cdots F_n$ the Fibonacci factorial. For every prime
$p$ there are infinitely many natural numbers $n$ such that for every $k$ with $1 \le k < n$ the
Fibonomial coefficient $F_n! / (F_k! \, F_{n-k}!)$ is an integer multiple of $p$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Corollary 4
(`integers-2024-A53-cor-4`). -/
public theorem infinite_setOf_prime_dvd_fibonomial {p : ℕ} (hp : p.Prime) :
    {n : ℕ | ∀ k, 1 ≤ k → k < n → ∃ z : ℤ,
      fibonacciFactorial n / (fibonacciFactorial k * fibonacciFactorial (n - k))
        = (p : ℚ) * z}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let s := Nat.fib B
  have grows (r : ℕ) : r < p ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      have h₂ := Nat.mul_le_mul_left (p ^ r) hp.two_le
      omega
  have hs := grows s
  have h := fib_multiple_exists (p ^ s) (pow_pos hp.pos s)
  let n := Nat.find h
  obtain ⟨hn, hdiv⟩ := Nat.find_spec h
  have hlarge : B < n := by
    by_contra! hle
    have hpow : p ^ s ≤ Nat.fib n := Nat.le_of_dvd (Nat.fib_pos.mpr hn) hdiv
    exact (Nat.not_le_of_lt hs) (hpow.trans (Nat.fib_mono hle))
  refine ⟨n, ?_, hlarge⟩
  intro k hk hkn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let b := n - (i + 1)
  have hsum : i + 1 + b = n := by dsimp [b]; omega
  obtain ⟨c, hc⟩ := integral_entry (i + 1) b
  obtain ⟨c', hc'⟩ := integral_entry i b
  have heq := adjacent i b
  rw [← hc, ← hc', show i + b + 1 = n by omega] at heq
  have heq' : Nat.fib (i+1) * c = Nat.fib n * c' := by exact_mod_cast heq
  have hpc : p ∣ c := by
    by_contra hnot
    have hcopp := (hp.coprime_iff_not_dvd.mpr hnot).pow_left s
    have hd : p ^ s ∣ Nat.fib (i+1) * c := heq' ▸ dvd_mul_of_dvd_left hdiv _
    exact (Nat.not_le_of_lt hkn) (Nat.find_min' h ⟨Nat.succ_pos i, hcopp.dvd_of_dvd_mul_right hd⟩)
  obtain ⟨z, hz⟩ := hpc
  refine ⟨z, ?_⟩
  change fibonacciFactorial n / (fibonacciFactorial (i+1) * fibonacciFactorial b) = _
  rw [← hsum]
  change entry (i+1) b = _
  rw [← hc, hz]
  norm_cast

end MetaMathlibExt
