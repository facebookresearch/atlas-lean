/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RealProgressionMembership
import MathlibExt.Combinatorics.Additive.CoprimeDenominatorProgressions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
* The conversion from nonnegative natural to integer exclusion adapts `not_int_of_not_nat`
  from `UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapLargeDiff.lean`.
  The reflection and counting arguments parallel `interval_add_ap_eq`, `ap_add_ap` and
  `ap_sub_lower_bound` in `UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPNatOfTwoMulSubOneLe.lean`.
-/

namespace MetaMathlibExt

open scoped Pointwise

private theorem ne_intCast_of_nonneg_not_mem_nat {y : ℝ} (hy : 0 ≤ y)
    (h : y ∉ Set.range ((↑) : ℕ → ℝ)) (k : ℤ) : y ≠ k := by
  rintro rfl
  have hk : 0 ≤ k := by exact_mod_cast hy
  exact h ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg hk⟩

private theorem card_add_interval_eq_card_sub (A : Finset ℝ) (n : ℕ) :
    (A + realIntervalSet n).card = (A - realIntervalSet n).card := by
  classical
  let c : ℝ := ((n - 1 : ℕ) : ℝ)
  have reflect {y : ℝ} (hy : y ∈ realIntervalSet n) : c - y ∈ realIntervalSet n := by
    obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet_iff.mp hy
    exact mem_realIntervalSet_iff.mpr ⟨n - 1 - i, by omega, Nat.cast_sub (by omega)⟩
  have h : (A - realIntervalSet n).image (· + c) = A + realIntervalSet n := by
    ext z
    constructor
    · rintro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hw
      exact Finset.mem_add.mpr ⟨a, ha, c - b, reflect hb, by ring⟩
    · rintro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      exact Finset.mem_image.mpr ⟨a - (c - b), Finset.mem_sub.mpr
        ⟨a, ha, c - b, reflect hb, rfl⟩, by ring⟩
  rw [← h, Finset.card_image_of_injective _ (add_left_injective c)]

private theorem card_progression_add_le (x : ℝ) (m d : ℕ) (hd : (d : ℝ) ≠ 0) :
    (realAPSet x m (d : ℝ) + realAPSet x m (d : ℝ)).card ≤ 2 * m + 1 := by
  classical
  calc
    _ ≤ (realAPSet (2 * x) (2 * m) (d : ℝ)).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨i, hi, rfl⟩ := mem_realAPSet_iff.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_realAPSet_iff.mp hb
      exact mem_realAPSet_iff.mpr ⟨i + j, by omega, by push_cast; ring⟩
    _ = _ := card_realAPSet _ _ hd

-- The two translates of the progression by 0 and 1 already provide enough differences.
private theorem card_interval_sub_progression_ge (n m d : ℕ) (x : ℝ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    2 * m + 1 ≤ (realIntervalSet n - realAPSet x m (d : ℝ)).card := by
  classical
  let J := realAPSet x m (d : ℝ)
  let P := J.image (fun y => -y)
  let Q := J.image (fun y => 1 - y)
  have hsub : P ∪ Q ⊆ realIntervalSet n - J := by
    intro z hz
    rcases Finset.mem_union.mp hz with hp | hq
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_sub.mpr ⟨0, mem_realIntervalSet_iff.mpr ⟨0, by omega, by simp⟩,
        y, hy, zero_sub y⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_sub.mpr ⟨1, mem_realIntervalSet_iff.mpr ⟨1, by omega, by simp⟩, y, hy, rfl⟩
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzP
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hzQ
    obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp ha
    obtain ⟨j, _, rfl⟩ := mem_realAPSet_iff.mp hb
    have h : (((j : ℤ) - (i : ℤ)) * (d : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    have h' : ((j : ℤ) - (i : ℤ)) * (d : ℤ) = 1 := by exact_mod_cast h
    have hd1 : (d : ℤ) ∣ 1 := ⟨(j : ℤ) - i, by rw [mul_comm, h']⟩
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd1
    omega
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have hP : P.card = m + 1 := by
    rw [Finset.card_image_of_injective _ neg_injective, card_realAPSet _ _ hd0]
  have hQ : Q.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (sub_right_injective (b := (1 : ℝ))),
      card_realAPSet _ _ hd0]
  change 2 * m + 1 ≤ (realIntervalSet n - J).card
  omega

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
      exact ⟨ne_intCast_of_nonneg_not_mem_nat hx₀.le hnat.1,
        ne_intCast_of_nonneg_not_mem_nat (by linarith) hnat.2⟩
  let I := realIntervalSet n
  let J := realAPSet x m (d : ℝ)
  let A := I ∪ J
  have hdisj : Disjoint (A - I) (I - J) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_sub.mp hz
    obtain ⟨c, hc, e, he, hce⟩ := Finset.mem_sub.mp hz'
    obtain ⟨i, _, rfl⟩ := mem_realIntervalSet_iff.mp hb
    obtain ⟨j, _, rfl⟩ := mem_realIntervalSet_iff.mp hc
    obtain ⟨k, _, rfl⟩ := mem_realAPSet_iff.mp he
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨l, _, rfl⟩ := mem_realIntervalSet_iff.mp ha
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
  rw [card_add_interval_eq_card_sub A n] at hsum_le
  change ((A + I) ∪ (J + J)).card ≤ (A - I).card + (J + J).card at hsum_le
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hJJ := card_progression_add_le x m d hd0
  have hIJ := card_interval_sub_progression_ge n m d x (by omega) hd₁
  change ¬ (A - A).card < (A + A).card
  rw [hsum]
  change (J + J).card ≤ 2 * m + 1 at hJJ
  change 2 * m + 1 ≤ (I - J).card at hIJ
  omega

end MetaMathlibExt
