/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ExtraTribLeftExtension

/-!
# Finite difference-inversion of extraTribs

An extraTrib, a two-sided integer Tribonacci sequence that is eventually strictly positive,
cannot start an infinite chain of extraTrib difference-inverses. The third forward difference
of a sequence satisfying the Tribonacci recurrence is twice an integral linear combination
of its terms. In an infinite chain this forces every initial term to be divisible by every
power of two, contradicting eventual strict positivity.

## References

* Eric Chen, Adam Ge, Andrew Kalashnikov, Ella Kim, Evin Liang, Mira Lubashev, Matthew Qian,
  Rohith Raghavan, Benjamin Taycher, Samuel Wang and Tanya Khovanova,
  *Generalizing the Wythoff Array and Other Fibonacci Facts to Tribonacci Numbers*,
  Journal of Integer Sequences **28** (2025), Article 25.5.4, pp. 1–31, Theorem 10 (p. 16).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Khovanova/khova43.pdf
-/

namespace MetaMathlibExt

/-- **ExtraTribs cannot be inverted forever.** Let $S$ be an extraTrib. There is no sequence
$S_0, S_1, S_2, \dots$ of functions $\mathbb{Z} \to \mathbb{Z}$ with $S_0 = S$ such that for
every $k \ge 0$ the function $S_{k+1}$ is an extraTrib and a difference-inverse of $S_k$, that
is, $S_{k+1}(n+1) - S_{k+1}(n) = S_k(n)$ for all $n \in \mathbb{Z}$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Theorem 10 (`jis-2025-25.5.4-thm-10`). -/
public theorem extraTrib_not_infinitely_invertible (S : ℤ → ℤ) (hS : IsExtraTrib S) :
    ¬ ∃ f : ℕ → ℤ → ℤ, f 0 = S ∧
      ∀ k, IsExtraTrib (f (k + 1)) ∧ ∀ n, f (k + 1) (n + 1) - f (k + 1) n = f k n := by
  rintro ⟨f, hf₀, hf⟩
  -- Expand three differences and eliminate the last term by the recurrence.
  have step (k : ℕ) (n : ℤ) :
      f k n = 2 * (2 * f (k + 3) (n + 1) - f (k + 3) (n + 2)) := by
    have d (j : ℕ) (i : ℤ) := (hf j).2 i
    have hrec := (hf (k + 2)).1.1 n
    rw [← d k n, ← d (k + 1) (n + 1), ← d (k + 1) n,
      ← d (k + 2) (n + 1 + 1), ← d (k + 2) (n + 1), ← d (k + 2) n]
    rw [show n + 1 + 1 + 1 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega,
      hrec, show k + 2 + 1 = k + 3 by rfl]
    omega
  have hdvd (j : ℕ) : ∀ (k : ℕ) (n : ℤ), (2 : ℤ) ^ j ∣ f k n := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro k n
      rw [step, Int.pow_succ']
      exact Int.mul_dvd_mul_left 2
        (Int.dvd_sub (Int.dvd_mul_of_dvd_right (ih (k + 3) (n + 1))) (ih (k + 3) (n + 2)))
  obtain ⟨N, hN⟩ := hS.2
  have hpos : 0 < S N := hN N (Int.le_refl N)
  have hdiv := hdvd (S N).natAbs 0 N
  rw [hf₀] at hdiv
  have hdiv' : 2 ^ (S N).natAbs ∣ (S N).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdiv
  exact Nat.not_le_of_gt Nat.lt_two_pow_self
    (Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hdiv')

end MetaMathlibExt
