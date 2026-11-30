/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# A binomial sum for the Schreier parent sequence b

The summands satisfy Pascal's rule after a shift by the long step of the recurrence.
The cutoff keeps the sum empty before the first nonzero value of the sequence.

## References

* Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
  Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
  [Article A53](https://math.colgate.edu/~integers/aa53/aa53.pdf), Section 3, Proposition 1.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Parent sequence b for Schreier-type multisets.** For natural numbers $s$ and $p$, the
sequence $b^{(s)}_{p,n}$, $n \ge 0$, is defined by $b^{(s)}_{p,n} = 0$ for $n \le (p - 1)s$,
$b^{(s)}_{p,n} = 1$ for $(p - 1)s < n \le ps + 1$, and
$b^{(s)}_{p,n} = b^{(s)}_{p,n-1} + b^{(s)}_{p,n-1-ps}$ for $n \ge ps + 2$, where $p - 1$ is read
as $0$ when $p = 0$.

The paper indexes from $n = 1$; here $b^{(s)}_{p,0} = 0$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 3 (definition of `b^{(s)}_{p,n}`). -/
def schreierParentB (s p : ℕ) (n : ℕ) : ℕ :=
  if n ≤ (p - 1) * s then 0
  else if _h : n ≤ p * s + 1 then 1
  else schreierParentB s p (n - 1) + schreierParentB s p (n - 1 - p * s)
decreasing_by all_goals omega

/-- **The parent sequence b vanishes for small indices.** For natural numbers $s$ and $p$, let
$b^{(s)}_{p,n}$ be the parent sequence: $0$ for $n \le (p - 1)s$, $1$ for
$(p - 1)s < n \le ps + 1$, and $b^{(s)}_{p,n} = b^{(s)}_{p,n-1} + b^{(s)}_{p,n-1-ps}$ for
$n \ge ps + 2$, where $p - 1$ is read as $0$ when $p = 0$. Then $b^{(s)}_{p,n} = 0$
for every natural number $n$ with $n \le (p - 1)s$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 3. -/
theorem schreierParentB_of_le {s p n : ℕ} (hn : n ≤ (p - 1) * s) : schreierParentB s p n = 0 := by
  rw [schreierParentB]
  simp [hn]

/-- **The parent sequence b equals one on its initial window.** For natural numbers $s$ and $p$,
let $b^{(s)}_{p,n}$ be the parent sequence: $0$ for $n \le (p - 1)s$, $1$ for
$(p - 1)s < n \le ps + 1$, and $b^{(s)}_{p,n} = b^{(s)}_{p,n-1} + b^{(s)}_{p,n-1-ps}$ for
$n \ge ps + 2$, where $p - 1$ is read as $0$ when $p = 0$. Then $b^{(s)}_{p,n} = 1$ for every
natural number $n$ with $(p - 1)s < n \le ps + 1$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 3. -/
theorem schreierParentB_of_mem {s p n : ℕ} (h₁ : (p - 1) * s < n) (h₂ : n ≤ p * s + 1) :
    schreierParentB s p n = 1 := by
  rw [schreierParentB]
  split_ifs <;> first | rfl | omega

/-- **Recurrence for the parent sequence b.** For natural numbers $s$ and $p$, let
$b^{(s)}_{p,n}$ be the parent sequence: $0$ for $n \le (p - 1)s$, $1$ for
$(p - 1)s < n \le ps + 1$, and $b^{(s)}_{p,n} = b^{(s)}_{p,n-1} + b^{(s)}_{p,n-1-ps}$ for
$n \ge ps + 2$, where $p - 1$ is read as $0$ when $p = 0$. Then
$b^{(s)}_{p,n} = b^{(s)}_{p,n-1} + b^{(s)}_{p,n-1-ps}$ for every natural number $n \ge ps + 2$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 3. -/
theorem schreierParentB_rec {s p n : ℕ} (hn : p * s + 2 ≤ n) :
    schreierParentB s p n = schreierParentB s p (n - 1) + schreierParentB s p (n - 1 - p * s) := by
  have : (p - 1) * s ≤ p * s := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [schreierParentB]
  split_ifs <;> first | rfl | omega

end

-- Set excluded terms to zero so that both sides of the recurrence can use the same range.
private def parentBTerm (d a n i : ℕ) : ℕ :=
  if (d + 1) * i + a + 1 ≤ n then (n - a - 1 - d * i).choose i else 0

private theorem parentBTerm_succ (d a n i : ℕ) :
    parentBTerm d a n (i + 1) =
      parentBTerm d a (n - 1 - d) i + parentBTerm d a (n - 1) (i + 1) := by
  simp only [parentBTerm, Nat.mul_succ, Nat.add_mul, Nat.one_mul]
  by_cases h : d * i + i + a + d + 2 < n
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have htop : n - a - 1 - (d * i + d) = (n - 1 - d - a - 1 - d * i) + 1 := by omega
    rw [htop, Nat.choose_succ_succ', show n - 1 - a - 1 - (d * i + d) =
      n - 1 - d - a - 1 - d * i by omega]
  · by_cases heq : d * i + i + a + d + 2 = n
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        show n - a - 1 - (d * i + d) = i + 1 by omega,
        show n - 1 - d - a - 1 - d * i = i by omega]
      simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

private theorem parentBSum_rec {d a n b : ℕ} (ha : a ≤ d) (hn : d + 2 ≤ n)
    (hb : n ≤ d * (b + 1)) :
    ∑ i ∈ Finset.range (b + 1), parentBTerm d a n i =
      ∑ i ∈ Finset.range (b + 1), parentBTerm d a (n - 1) i +
      ∑ i ∈ Finset.range (b + 1), parentBTerm d a (n - 1 - d) i := by
  rw [Nat.mul_succ] at hb
  have hlast : parentBTerm d a (n - 1 - d) b = 0 := by
    simp only [parentBTerm, Nat.add_mul, Nat.one_mul, ite_eq_right (by omega :
      ¬ (d * b + b + a + 1 ≤ n - 1 - d))]
  have hzero (m : ℕ) (hm : a < m) : parentBTerm d a m 0 = 1 := by
    simp [parentBTerm, show a + 1 ≤ m by omega]
  rw [Finset.sum_range_succ' (parentBTerm d a n), Finset.sum_range_succ' (parentBTerm d a (n - 1)),
    Finset.sum_range_succ (parentBTerm d a (n - 1 - d)), hlast, add_zero,
    hzero n (by omega), hzero (n - 1) (by omega),
    Finset.sum_congr rfl (fun i _ => parentBTerm_succ d a n i), Finset.sum_add_distrib]
  ac_rfl

-- Keep the range fixed while comparing the recurrence with its two smaller indices.
private theorem parentB_eq_sum_range (s p n b : ℕ) (hb : n ≤ s * p * (b + 1)) :
    schreierParentB s p n = ∑ i ∈ Finset.range (b + 1), parentBTerm (s * p) (s * (p - 1)) n i := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₀ : n ≤ s * (p - 1)
    · rw [schreierParentB_of_le (by rwa [Nat.mul_comm])]
      exact (Finset.sum_eq_zero fun i _ => ite_eq_right (by omega :
        ¬ ((s * p + 1) * i + s * (p - 1) + 1 ≤ n))).symm
    by_cases h₁ : n ≤ s * p + 1
    · rw [schreierParentB_of_mem (by rwa [Nat.mul_comm, ← not_le]) (by rwa [Nat.mul_comm p s]),
        Finset.sum_range_succ']
      have htail : ∀ i, parentBTerm (s * p) (s * (p - 1)) n (i + 1) = 0 := by
        intro i
        apply ite_eq_right
        rw [Nat.mul_succ]
        omega
      simp only [htail, Finset.sum_const_zero, zero_add]
      simp [parentBTerm, show s * (p - 1) + 1 ≤ n by omega]
    · have hrec := schreierParentB_rec (s := s) (p := p) (n := n) (by rw [Nat.mul_comm]; omega)
      rw [Nat.mul_comm p s] at hrec
      rw [hrec, ih (n - 1) (by omega) (by omega), ih (n - 1 - s * p) (by omega) (by omega),
        parentBSum_rec (Nat.mul_le_mul_left s (Nat.sub_le p 1)) (by omega) hb]

/-- **Binomial-sum formula for the parent sequence b.** Let $b^{(s)}_{p,n}$ be the parent
sequence: $0$ for $n \le (p - 1)s$, $1$ for $(p - 1)s < n \le ps + 1$, and
$b^{(s)}_{p,n} = b^{(s)}_{p,n-1} + b^{(s)}_{p,n-1-ps}$ for $n \ge ps + 2$. For positive integers
$s$, $p$ and $n$,

$$b^{(s)}_{p,n} = \sum_{i=0}^{\lfloor (n - s(p-1) - 1)/(sp+1) \rfloor}
\binom{n - s(p-1) - 1 - spi}{i},$$

where the sum is empty when $n \le s(p - 1)$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Proposition 1 (`integers-2026-A53-prop-1`). -/
public theorem schreierParentB_eq_sum_choose {s p n : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hn : 1 ≤ n) :
    schreierParentB s p n =
      ∑ i ∈ (Finset.range n).filter (fun i => (s * p + 1) * i + s * (p - 1) + 1 ≤ n),
        (n - s * (p - 1) - 1 - s * p * i).choose i := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hbound : b + 1 ≤ s * p * (b + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hs hp)
  simpa only [Finset.sum_filter, parentBTerm] using parentB_eq_sum_range s p (b + 1) b hbound

end MetaMathlibExt
