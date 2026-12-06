/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumNegOnePowSubOdd
import all MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumNegOnePowSubOdd

/-!
# Alternating sums of differences of even-order Fibonacci step numbers

The even-order case: for orders `2m - 2` and `2m`, the alternating partial sums of the differences
of the Fibonacci step numbers equal a single convolution value, up to sign. It follows from the
telescoping identity for orders `a` and `a + 2` proved in
`FibStepConvolutionSumNegOnePowSubOdd`, taken at `a = 2m - 2`; that module treats the odd-order
case.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Theorem 15,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

/-- **Alternating sum of differences of $2m$-step and $(2m-2)$-step Fibonacci numbers.** Write
$F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later
term is the sum of the $m$ terms before it, terms at negative indices being $0$). For all natural
numbers $m \ge 2$ and $n \ge 2m - 1$,
$$\sum_{j=0}^{n-1} (-1)^j \bigl(F^{(2m)}_j - F^{(2m-2)}_j\bigr) =
(-1)^{n+1} \sum_{j=0}^{n-2m+1} F^{(2m)}_j F^{(2m-2)}_{n-2m+1-j}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 15. -/
public theorem sum_neg_one_pow_sub_even (m n : ℕ)
    (hm : 2 ≤ m) (hn : 2 * m - 1 ≤ n) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j *
        (fibStep (2 * m) j - fibStep (2 * m - 2) j) =
      (-1 : ℤ) ^ (n + 1) *
        ∑ j ∈ Finset.range (n - 2 * m + 2),
          fibStep (2 * m) j * fibStep (2 * m - 2) (n - 2 * m + 1 - j) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hn' : 2 * q + 3 ≤ n := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn'
  have h1 : 2 * (q + 2) = (2 * q + 2) + 2 := by ring
  have h2 : 2 * (q + 2) - 2 = 2 * q + 2 := by omega
  refine Int.cast_injective (α := ℚ) ?_
  have key := alt_sum (2 * q + 2) r
  rcases r with _ | r
  · have h5 : 2 * q + 3 + 0 - 2 * (q + 2) + 1 = 1 := by omega
    have h6 : 2 * q + 3 + 0 - 2 * (q + 2) + 2 = 2 := by omega
    rw [h5, h6, h2, h1]
    push_cast
    rw [show 2 * q + 3 + 0 = 2 * q + 2 + 1 + 0 by ring, key, convSum_zero]
    simp [Finset.sum_range_succ, fibStep, fibStepSeq]
  · have h3 : 2 * q + 3 + (r + 1) - 2 * (q + 2) + 2 = r + 2 := by omega
    have h4 : 2 * q + 3 + (r + 1) - 2 * (q + 2) + 1 = r + 1 := by omega
    rw [h3, h4, h2, h1]
    push_cast
    rw [show 2 * q + 3 + (r + 1) = 2 * q + 2 + 1 + (r + 1) by ring, key, convSum]

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
