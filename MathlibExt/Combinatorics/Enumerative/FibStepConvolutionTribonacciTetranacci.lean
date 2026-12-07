/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import all MathlibExt.Combinatorics.Enumerative.FibStepConvolution

/-!
# Tribonacci–tetranacci convolution

The consecutive-order coefficient identity from `FibStepConvolution` gives the
tribonacci–tetranacci convolution at order three.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, pp. 4–5, Theorem 1 and
  Corollary 2, <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
* Robert Frontczak, *Some Fibonacci-Lucas-Tribonacci-Lucas Identities*, The Fibonacci Quarterly
  56 (2018), pp. 263–274, Theorem 2.1. The source credits this theorem for Corollary 2's
  Fibonacci–tribonacci identity, the preceding case of the same generating-function argument.
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

/-- **Convolution of the Fibonacci 3-step and 4-step numbers.** Let $T_j$ and $Q_j$ be the
Fibonacci $3$-step and $4$-step numbers, where the Fibonacci $k$-step numbers start $0, 1$ and
each later term is the sum of the $k$ terms before it (terms of negative index being $0$). For
every natural number $n$,

$$\sum_{j=0}^{n} T_j \, Q_{n-j} = Q_{n+3} - T_{n+3}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 2. -/
public theorem sum_trib_mul_tetra (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), fibStep 3 j * fibStep 4 (n - j) =
      fibStep 4 (n + 3) - fibStep 3 (n + 3) :=
  sum_fibStep_mul_succ_eq_sub 3 n

private theorem fibStep_step_after_window (m t : ℕ) (hm : 2 ≤ m) :
    fibStep m (t + m + 1) = 2 * fibStep m (t + m) - fibStep m t := by
  let f (j : ℕ) := fibStep m (t + j)
  have h : (∑ j ∈ Finset.range m, f j) + f m =
      (∑ j ∈ Finset.range m, f (j + 1)) + f 0 :=
    (Finset.sum_range_succ f m).symm.trans (Finset.sum_range_succ' f m)
  have hcur : (∑ j ∈ Finset.range m, f j) = fibStep m (t + m) :=
    (fibStep_eq_sum_prev m t hm).symm
  have hnext : (∑ j ∈ Finset.range m, f (j + 1)) = fibStep m (t + m + 1) := by
    simpa only [f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (fibStep_eq_sum_prev m (t + 1) hm).symm
  rw [hcur, hnext] at h
  change fibStep m (t + m) + fibStep m (t + m) = fibStep m (t + m + 1) + fibStep m t at h
  omega

/-- **Convolution of the Fibonacci 3-step and 4-step numbers as a sum weighted by powers of 2.**
Let $T_j$ and $Q_j$ be the Fibonacci $3$-step and $4$-step numbers, where the Fibonacci $k$-step
numbers start $0, 1$ and each later term is the sum of the $k$ terms before it (terms of negative
index being $0$). For every natural number $n$,

$$\sum_{j=0}^{n+2} T_j \, Q_{n+2-j} = \sum_{j=0}^{n} 2^j \bigl(T_{n+1-j} - Q_{n-j}\bigr).$$

This is the case $m = 4$ of the paper's Theorem 12 with $n$ replaced by $n + 2$. The paper prints
$Q_{n-j}$ in place of $Q_{n+2-j}$ on the left; as printed, the identity fails at $n = 0$, where
the left side is $0$ and the right side is $1$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 13. -/
public theorem sum_trib_mul_tetra_eq (n : ℕ) :
    ∑ j ∈ Finset.range (n + 3), fibStep 3 j * fibStep 4 (n + 2 - j) =
      ∑ j ∈ Finset.range (n + 1), 2 ^ j *
        (fibStep 3 (n + 1 - j) - fibStep 4 (n - j)) := by
  let w (k : ℕ) : ℤ := ∑ j ∈ Finset.range (k + 1), 2 ^ j *
    (fibStep 3 (k + 1 - j) - fibStep 4 (k - j))
  -- Splitting off the j = 0 term shifts all remaining weights by one power of two.
  have hw (k : ℕ) : w (k + 1) = 2 * w k + (fibStep 3 (k + 2) - fibStep 4 (k + 1)) := by
    dsimp only [w]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.sub_zero, pow_zero, one_mul]
    apply congrArg (fun s : ℤ => s + (fibStep 3 (k + 2) - fibStep 4 (k + 1)))
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ', mul_assoc, show k + 1 + 1 - (j + 1) = k + 1 - j by omega,
      show k + 1 - (j + 1) = k - j by omega]
  have h (k : ℕ) : w k = fibStep 4 (k + 5) - fibStep 3 (k + 5) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k.succ = k + 1 from rfl, hw, ih]
      have h₃ := fibStep_step_after_window 3 (k + 2) (by decide)
      have h₄ := fibStep_step_after_window 4 (k + 1) (by decide)
      change fibStep 3 (k + 6) = 2 * fibStep 3 (k + 5) - fibStep 3 (k + 2) at h₃
      change fibStep 4 (k + 6) = 2 * fibStep 4 (k + 5) - fibStep 4 (k + 1) at h₄
      change 2 * (fibStep 4 (k + 5) - fibStep 3 (k + 5)) +
        (fibStep 3 (k + 2) - fibStep 4 (k + 1)) = fibStep 4 (k + 6) - fibStep 3 (k + 6)
      omega
  rw [sum_trib_mul_tetra (n + 2)]
  exact (h n).symm

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
