/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentities
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.HoradamGeneralizedCatalanIdentity

/-!
# Sums of (a, b)-Lucas numbers weighted by powers of `-b`

Each `(a, b)`-Lucas number is a combination of two consecutive `(a, b)`-Fibonacci numbers,
`L_{m+1} = F_{m+2} + b F_m`. Adding the next term to a sum weighted by powers of `-b` multiplies the
old sum by `-b`, so both sums follow by induction on the number of terms. For complex $a,b$ with
$b \ne 0$ and natural $n,m$, the same argument gives the shifted odd-index sum, and the shifted
even-index sum when $m \ge 1$. The product forms use the two Fibonacci doubling identities,
without any restriction on $a^2 + 4b$.

## References

* Emil Daniel Schwab, *Fibonacci Numbers via Dirichlet Convolution and Lucas Numbers via Unitary
  Convolution*, Journal of Integer Sequences 28 (2025), Article 25.1.7, pp. 1–18,
  Theorem 5(a) and (b), p. 8, and Remark 7, equations (12)–(13), p. 10.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Schwab/schwab3.pdf
* B. Demirtürk Bitim and N. Topal, *(p, q)-Fibonacci and (p, q)-Lucas sums by the derivatives
  of some polynomials*, Communications Faculty of Sciences University of Ankara Series A1
  Mathematics and Statistics 68(2) (2019), pp. 1733–1741, equation (2.3) and Corollary 2,
  cited in Schwab's Remark 7. https://doi.org/10.31801/cfsuasmas.551883
* Aram Tangboonduangjit and Thotsaporn Thanatipanonda, *Determinants Containing Powers of
  Generalized Fibonacci Numbers*, Journal of Integer Sequences 19 (2016), Article 16.7.1,
  pp. 1–9, Proposition 1 (Generalized Catalan Identity), p. 3, used via
  `horadam_generalized_catalan_identity`.
  https://cs.uwaterloo.ca/journals/JIS/VOL19/Tangboonduangjit/aram5.pdf

The shifted telescope uses `lucasAB_succ_eq` and `sum_range_succ_neg_pow` from this module's
proof of `sum_neg_b_pow_lucasAB`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted

/-- A Lucas number is `F_{m+2} + b F_m`. -/
private theorem lucasAB_succ_eq (a b : ℂ) (m : ℕ) :
    lucasAB a b (m + 1) = fibAB a b (m + 2) + b * fibAB a b m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [fibAB_add_two]
  | one =>
    simp [fibAB_add_two, lucasAB_add_two]
    ring
  | more n ih1 ih2 =>
    rw [lucasAB_add_two, ih2, ih1, fibAB_add_two a b (n + 2), fibAB_add_two a b n]
    ring

/-- Adding a term to a sum weighted by powers of `-b` multiplies the old sum by `-b`. -/
private theorem sum_range_succ_neg_pow (b : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), (-b) ^ (n + 1 - i) * f i =
      (-b) * ∑ i ∈ Finset.range (n + 1), (-b) ^ (n - i) * f i + f (n + 1) := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
    ring
  · simp

/-- **Sums of (a, b)-Lucas numbers weighted by powers of -b.** Let $a, b$ be complex numbers
with $b \ne 0$, and let $(F_n)$ and $(L_n)$ be the $(a, b)$-Fibonacci and $(a, b)$-Lucas
numbers. Then for every integer $n \ge 0$,
$$\sum_{i=0}^{n} (-b)^{n-i} L_{2i+1} = F_{2n+2}
\quad\text{and}\quad \sum_{i=0}^{n} (-b)^{n-i} L_{2i} = F_{2n+1} + (-b)^n.$$

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Theorem 5(a). -/
public theorem sum_neg_b_pow_lucasAB (a b : ℂ) (hb : b ≠ 0)
    (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * i + 1) =
      fibAB a b (2 * n + 2)) ∧
    (∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * i) =
      fibAB a b (2 * n + 1) + (-b) ^ n) := by
  have _ : b ≠ 0 := hb
  induction n with
  | zero => norm_num [fibAB_add_two]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [sum_range_succ_neg_pow b (fun i => lucasAB a b (2 * i + 1)) n, h1,
        show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring, lucasAB_succ_eq,
        show 2 * (n + 1) + 2 = 2 * n + 2 + 2 by ring]
      ring
    · rw [sum_range_succ_neg_pow b (fun i => lucasAB a b (2 * i)) n, h2,
        show 2 * (n + 1) = (2 * n + 1) + 1 by ring, lucasAB_succ_eq,
        show 2 * n + 1 + 1 + 1 = 2 * n + 1 + 2 by ring]
      ring

-- The two parities of Fibonacci doubling follow from the addition and Cassini
-- instances of the generalized Catalan identity.
private theorem fibAB_doubling (a b : ℂ) (u : ℕ) :
    fibAB a b (2 * u) = fibAB a b u * lucasAB a b u ∧
    fibAB a b (2 * u + 1) = fibAB a b (u + 1) * lucasAB a b u - (-b) ^ u := by
  cases u with
  | zero => norm_num
  | succ u =>
    have hrec := fibAB_add_two a b
    have h := MetaMathlibExt.horadam_generalized_catalan_identity a b
      (fibAB a b) (fibAB a b) (fibAB a b) hrec hrec hrec (fibAB_zero a b) (fibAB_one a b)
    have he := h 1 (u + 1) u
    rw [show 1 + (u + 1) + u = 2 * (u + 1) by omega,
      show 1 + (u + 1) = u + 2 by omega, show 1 + u = u + 1 by omega] at he
    have ho := h 1 (u + 1) (u + 1)
    rw [show 1 + (u + 1) + (u + 1) = 2 * (u + 1) + 1 by omega,
      show 1 + (u + 1) = u + 2 by omega] at ho
    simp only [fibAB_zero, fibAB_one, zero_mul, one_mul, sub_zero, pow_one] at he ho
    have hc := h u 1 1
    simp only [fibAB_zero, fibAB_one, zero_mul, mul_one, sub_zero] at hc
    constructor
    · rw [lucasAB_succ_eq]
      linear_combination -he
    · rw [lucasAB_succ_eq, pow_succ]
      linear_combination -ho + b * hc

-- The same telescope applies to both parities by starting at Lucas index k + 1.
private theorem sum_neg_b_pow_lucasAB_stride (a b : ℂ) (k n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-b) ^ (n - i) * lucasAB a b (2 * i + (k + 1)) =
      fibAB a b (2 * n + (k + 2)) + b * (-b) ^ n * fibAB a b k := by
  induction n with
  | zero => simp [lucasAB_succ_eq]
  | succ n ih =>
    rw [sum_range_succ_neg_pow b (fun i => lucasAB a b (2 * i + (k + 1))) n, ih,
      show 2 * (n + 1) + (k + 1) = (2 * n + (k + 2)) + 1 by omega,
      lucasAB_succ_eq, show 2 * n + (k + 2) + 2 = 2 * (n + 1) + (k + 2) by omega,
      pow_succ]
    ring

/-- **Shifted sums of (a, b)-Lucas numbers weighted by powers of -b.** Let $a, b$ be complex
numbers with $b \ne 0$, and let $(F_n)$ and $(L_n)$ be the $(a, b)$-Fibonacci and
$(a, b)$-Lucas numbers. Then for all integers $m, n \ge 0$,
$$\sum_{i=0}^{n} (-b)^{n-i} L_{2(i+m)+1} = F_{2(n+m)+2} + (-1)^n b^{n+1} F_{2m},$$
and this sum also equals $F_{n+m+1} L_{n+m+1} + (-1)^n b^{n+1} F_m L_m$. If moreover $m \ge 1$,
then
$$\sum_{i=0}^{n} (-b)^{n-i} L_{2(i+m)} = F_{2(n+m)+1} + (-1)^n b^{n+1} F_{2m-1},$$
and this sum also equals $F_{n+m+1} L_{n+m} + (-1)^n b^{n+1} F_m L_{m-1}$.

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Theorem 5(b). -/
public theorem sum_neg_b_pow_lucasAB_shift (a b : ℂ) (hb : b ≠ 0)
    (m n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * (i + m) + 1) =
      fibAB a b (2 * (n + m) + 2) +
        (-1) ^ n * b ^ (n + 1) * fibAB a b (2 * m) ∧
    ∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * (i + m) + 1) =
      fibAB a b (n + m + 1) * lucasAB a b (n + m + 1) +
        (-1) ^ n * b ^ (n + 1) * fibAB a b m * lucasAB a b m) ∧
    (1 ≤ m →
      ∑ i ∈ Finset.range (n + 1),
          (-b) ^ (n - i) * lucasAB a b (2 * (i + m)) =
        fibAB a b (2 * (n + m) + 1) +
          (-1) ^ n * b ^ (n + 1) * fibAB a b (2 * m - 1) ∧
      ∑ i ∈ Finset.range (n + 1),
          (-b) ^ (n - i) * lucasAB a b (2 * (i + m)) =
        fibAB a b (n + m + 1) * lucasAB a b (n + m) +
          (-1) ^ n * b ^ (n + 1) * fibAB a b m * lucasAB a b (m - 1)) := by
  -- Retain the source's hypothesis; the recurrence argument uses no divisions.
  have _ : b ≠ 0 := hb
  have hweight : (-1 : ℂ) ^ n * b ^ (n + 1) = b * (-b) ^ n := by
    rw [show (-b) ^ n = (-1 : ℂ) ^ n * b ^ n by rw [← mul_pow, neg_one_mul], pow_succ]
    ring
  rw [hweight]
  have hOdd : ∑ i ∈ Finset.range (n + 1), (-b) ^ (n - i) * lucasAB a b (2 * (i + m) + 1) =
      fibAB a b (2 * (n + m) + 2) + b * (-b) ^ n * fibAB a b (2 * m) := by
    simpa only [show ∀ i : ℕ, 2 * i + (2 * m + 1) = 2 * (i + m) + 1 by intro; omega,
      show 2 * n + (2 * m + 2) = 2 * (n + m) + 2 by omega]
      using sum_neg_b_pow_lucasAB_stride a b (2 * m) n
  refine ⟨⟨hOdd, ?_⟩, ?_⟩
  · rw [hOdd, show 2 * (n + m) + 2 = 2 * (n + m + 1) by omega,
      (fibAB_doubling a b (n + m + 1)).1, (fibAB_doubling a b m).1]
    ring
  · intro hm
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = t + 1 := ⟨m - 1, by omega⟩
    have hidx : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
    have hEven :
        ∑ i ∈ Finset.range (n + 1), (-b) ^ (n - i) * lucasAB a b (2 * (i + (t + 1))) =
          fibAB a b (2 * (n + (t + 1)) + 1) + b * (-b) ^ n * fibAB a b (2 * (t + 1) - 1) := by
      simpa only [show ∀ i : ℕ, 2 * i + (2 * t + 1 + 1) = 2 * (i + (t + 1)) by intro; omega,
        show 2 * n + (2 * t + 1 + 2) = 2 * (n + (t + 1)) + 1 by omega,
        hidx] using sum_neg_b_pow_lucasAB_stride a b (2 * t + 1) n
    refine ⟨hEven, ?_⟩
    rw [hEven, hidx, (fibAB_doubling a b (n + (t + 1))).2, (fibAB_doubling a b t).2,
      Nat.add_sub_cancel, pow_add (-b) n (t + 1), pow_succ (-b) t]
    ring

end MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted
