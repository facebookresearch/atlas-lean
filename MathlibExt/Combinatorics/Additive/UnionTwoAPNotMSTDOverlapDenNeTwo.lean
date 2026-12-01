/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RealProgressionFinsetFacts
import MathlibExt.Combinatorics.Additive.CoprimeDenominatorProgressions
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPNatOfTwoMulSubOneLe
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapLargeDiff
import Mathlib.Tactic.Linarith

/-!
# An interval and an overlapping progression of denominator other than two

Let $n \ge 3$, $m \ge 2$ and $2 \le d \le n - 1$ be integers, and $0 < x < n - 1$.
If $x$ is irrational or has a reduced fractional part of denominator at least three,
the union of $I_n$ and $J(x,m,d)$ is not sum-dominant. Reflecting $I_n$ matches all
sums involving $I_n$ with differences having their second term in $I_n$. Differences
in the reverse direction are disjoint from these and suffice to cover the remaining sums.

## References

* Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
  with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58,
  pp. 1–24, Lemma 15 (pp. 14–15) and Lemma 18 (iii).
  https://math.colgate.edu/~integers/aa58/aa58.pdf
-/

namespace MetaMathlibExt

open scoped Pointwise

/-- **An interval and an overlapping progression with small integer step are not MSTD.** Let
$n \ge 3$, $m \ge 2$ and $d$ be natural numbers with $2 \le d \le n - 1$, and let $x$ be a real
number with $0 < x < n - 1$ such that either $x$ is irrational or $x = s + p/q$ for natural
numbers $s, p, q$ with $0 < p < q$, $q \ne 2$ and $\gcd(p, q) = 1$. Write
$I_n = \{0, 1, \dots, n - 1\}$ and $J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then
$I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 15
(`integers-2026-A58-lem-15`). -/
public theorem not_isMSTDSet_intervalAP_overlap_of_den_ne_two (n m d : ℕ) (x : ℝ)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hd₁ : 2 ≤ d)
    (hd₂ : d ≤ n - 1)
    (hxform : Irrational x ∨ ∃ s p q : ℕ, 0 < p ∧ p < q ∧ q ≠ 2 ∧ Nat.Coprime p q ∧
      x = s + (p : ℝ) / q)
    (hx₀ : 0 < x) (hx₁ : x < (n : ℝ) - 1) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m (d : ℝ)) := by
  classical
  -- The upper bounds and the lower bound on m retain the hypotheses of Lemma 15.
  have _ := And.intro hm (And.intro hd₂ hx₁)
  have hxZ : (∀ k : ℤ, x ≠ k) ∧ (∀ k : ℤ, 2 * x ≠ k) := by
    rcases hxform with hirr | ⟨s, p, q, hp, hpq, hq, hc, hx⟩
    · exact ⟨hirr.ne_int, fun k => by simpa using (hirr.natCast_mul (m := 2) (by decide)).ne_int k⟩
    · have hnat : x ∉ Set.range ((↑) : ℕ → ℝ) ∧ 2 * x ∉ Set.range ((↑) : ℕ → ℝ) := by
        simpa using add_mul_not_mem_nat_of_coprime_den x 0 s 0 p 0 q 1
          hc (Nat.coprime_one_right q) (by omega) hx (by simp) 0 0
      exact ⟨not_int_of_not_nat x hx₀.le hnat.1,
        not_int_of_not_nat (2 * x) (by linarith) hnat.2⟩
  let I := realIntervalSet n
  let J := realAPSet x m (d : ℝ)
  let A := I ∪ J
  have hdisj : Disjoint (A - I) (I - J) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_sub.mp hz
    obtain ⟨c, hc, e, he, hce⟩ := Finset.mem_sub.mp hz'
    obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp hb
    obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp hc
    obtain ⟨k, _, rfl⟩ := mem_realAPSet_iff.mp he
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨l, _, rfl⟩ := mem_realIntervalSet.mp ha
      apply hxZ.1 ((j : ℤ) - k * d - l + i)
      push_cast
      linarith
    · obtain ⟨l, _, rfl⟩ := mem_realAPSet_iff.mp ha
      apply hxZ.2 ((j : ℤ) - k * d - l * d + i)
      push_cast
      linarith
  have hI : I ⊆ A := Finset.subset_union_left
  have hJ : J ⊆ A := Finset.subset_union_right
  have hsum : A + A = (A + I) ∪ (J + J) := by
    have hJI : I + J ⊆ A + I := by
      rw [add_comm I J]
      exact Finset.add_subset_add hJ (by simp)
    have hAJ : A + J = (I + J) ∪ (J + J) := Finset.union_add
    change A + (I ∪ J) = _
    rw [Finset.add_union, hAJ, ← Finset.union_assoc, Finset.union_eq_left.mpr hJI]
  have hsub : (A - I) ∪ (I - J) ⊆ A - A :=
    Finset.union_subset (Finset.sub_subset_sub (by simp) hI) (Finset.sub_subset_sub hI hJ)
  have hsum_le := Finset.card_union_le (A + I) (J + J)
  have hdiff_ge := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hdiff_ge
  have hAI : (A + I).card = (A - I).card := card_add_realIntervalSet_eq_card_sub A n
  rw [hAI] at hsum_le
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hJJ : (J + J).card = 2 * m + 1 := card_realAPSet_add_self x m d hd0
  have hIJ : 2 * m + 2 ≤ (I - J).card := by
    rw [← Finset.card_neg (I - J), sub_eq_add_neg, neg_add_rev, neg_neg, ← sub_eq_add_neg]
    exact two_mul_add_two_le_card_realAPSet_sub_realIntervalSet n x m d (by omega) hd₁
  change ¬ (A - A).card < (A + A).card
  rw [hsum]
  omega

end MetaMathlibExt
