/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import MathlibExt.NumberTheory.ShiftedFloorThresholdCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Floor sums for shifted residue counts

A residue class of positive floor quotients is a disjoint union of levels. The size of each
level is the difference of two successive threshold counts. The first threshold has size `n`,
which accounts for the separate correction at residue one.

## References

* N. Dent and C. M. Shor, *On Residues of Rounded Shifted Fractions with a Common Numerator*,
  Journal of Integer Sequences 27 (2024), Proposition 25.
-/

namespace MetaMathlibExt

private theorem residueIndicator {n m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m)
    (q : ℤ) (hq : 1 ≤ q) (hqn : q ≤ n) :
    (if q ≡ (r : ℤ) [ZMOD m] then (1 : ℤ) else 0) =
      ∑ i ∈ Finset.range (n + 1), if q = (r : ℤ) + i * m then 1 else 0 := by
  by_cases h : q ≡ (r : ℤ) [ZMOD m]
  · obtain ⟨z, hz⟩ := Int.modEq_iff_add_fac.mp h.symm
    have hz₀ : 0 ≤ z := by
      by_contra! hn
      have hle : z ≤ -1 := by omega
      have hm₀ : 0 ≤ (m : ℤ) := by positivity
      have hx := mul_le_mul_of_nonneg_left hle hm₀
      nlinarith
    have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz₀
    have hzn : z.toNat ≤ n := by
      have hmx : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hx := mul_le_mul_of_nonneg_right hmx hz₀
      omega
    have heq : q = (r : ℤ) + z.toNat * m := by rw [hz', mul_comm]; exact hz
    rw [ite_eq_left h, Finset.sum_eq_single z.toNat, ite_eq_left heq]
    · intro b _ hne
      apply ite_eq_right
      intro hh
      have hmul : (b : ℤ) * m = z.toNat * (m : ℤ) := by omega
      have hbz : (b : ℤ) = z.toNat :=
        mul_right_cancel₀ (by exact_mod_cast (show m ≠ 0 by omega)) hmul
      exact hne (by exact_mod_cast hbz)
    · intro hmemb
      exact (hmemb (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    intro heq
    apply h
    apply Int.modEq_iff_add_fac.mpr
    refine ⟨-(i : ℤ), ?_⟩
    rw [heq]
    ring

private theorem residueCount_eq_tailSum (s : Finset ℕ) (f : ℕ → ℤ) {n m r : ℕ}
    (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) (hf : ∀ k ∈ s, 1 ≤ f k ∧ f k ≤ n) :
    ((s.filter (fun k => f k ≡ (r : ℤ) [ZMOD m])).card : ℤ) =
      ∑ i ∈ Finset.range (n + 1),
        (((s.filter (fun k => ((r + i * m : ℕ) : ℤ) ≤ f k)).card : ℤ) -
          ((s.filter (fun k => ((r + i * m + 1 : ℕ) : ℤ) ≤ f k)).card : ℤ)) := by
  simp_rw [Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [residueIndicator hm hr hrm (f k) (hf k hk).1 (hf k hk).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  split_ifs <;> omega

/-- **Floor-sum formulas for the shifted floor residue counts.** Let $n$ and $m$ be natural
numbers with $m \ge 2$, and let $\alpha$ and $\nu$ be real numbers with $0 \le \alpha < 1$,
$0 \le \nu < 1$ and $\nu \le n\alpha$. For an integer $r$ let $\mathcal N_{n,\alpha,\nu,r,m}$ be
the number of integers $k$ with $1 \le k \le n$ such that
$\lfloor (n - \nu)/k + \alpha \rfloor \equiv r \pmod m$. Then

$$\mathcal N_{n,\alpha,\nu,1,m} = n - \Bigl\lfloor \frac{n - \nu}{1 - \alpha} \Bigr\rfloor +
\sum_{i=0}^{n} \Bigl( \Bigl\lfloor \frac{n - \nu}{1 + im - \alpha} \Bigr\rfloor -
\Bigl\lfloor \frac{n - \nu}{2 + im - \alpha} \Bigr\rfloor \Bigr),$$

and for every natural number $r$ with $2 \le r \le m$,

$$\mathcal N_{n,\alpha,\nu,r,m} = \sum_{i=0}^{n} \Bigl( \Bigl\lfloor \frac{n - \nu}{r + im - \alpha}
\Bigr\rfloor - \Bigl\lfloor \frac{n - \nu}{r + 1 + im - \alpha} \Bigr\rfloor \Bigr).$$

The paper sums over all $i \ge 0$; the terms with $i > n$ vanish, because for them every
denominator exceeds $n - \nu \ge 0$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Proposition 25 (`jis-2024-24.2.5-prop-25`), for $n \ge 1$. The case $n = 0$
is derived here: $0 \le \nu \le n\alpha$ forces $\nu = 0$, the set of denominators is empty,
and every floor in both formulas is zero. -/
public theorem shiftedFloorResidueCount_eq_sum_floor_sub (n m : ℕ)
    (hm : 2 ≤ m) (α ν : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) (hnαν : ν ≤ n * α) :
    ((shiftedFloorResidueCount n α ν 1 m : ℤ) =
      n - ⌊((n : ℝ) - ν) / (1 - α)⌋ +
        ∑ i ∈ Finset.range (n + 1),
          (⌊((n : ℝ) - ν) / (1 + i * m - α)⌋ -
            ⌊((n : ℝ) - ν) / (2 + i * m - α)⌋)) ∧
    ∀ r : ℕ, 2 ≤ r → r ≤ m →
      (shiftedFloorResidueCount n α ν r m : ℤ) =
        ∑ i ∈ Finset.range (n + 1),
          (⌊((n : ℝ) - ν) / (r + i * m - α)⌋ -
            ⌊((n : ℝ) - ν) / (r + 1 + i * m - α)⌋) := by
  classical
  let f (k : ℕ) : ℤ := ⌊((n : ℝ) - ν) / k + α⌋
  let A (j : ℕ) : ℤ := ((Finset.Icc 1 n).filter (fun k => (j : ℤ) ≤ f k)).card
  let B (j : ℕ) : ℤ := ⌊((n : ℝ) - ν) / ((j : ℝ) - α)⌋
  have htails := shifted_floor_sequence_card_ge n α ν hα₀ hα₁ hν₀ hν₁ hnαν
  have hA₁ : A 1 = n := by
    dsimp only [A, f, Nat.cast_one]
    exact_mod_cast htails.1
  have hA (j : ℕ) (hj : 2 ≤ j) : A j = B j := htails.2 j hj
  have hf (k : ℕ) (hk : k ∈ Finset.Icc 1 n) : 1 ≤ f k ∧ f k ≤ n := by
    obtain ⟨hk₁, hkn⟩ := Finset.mem_Icc.mp hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk₁' : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    constructor
    · apply Int.le_floor.mpr
      push_cast
      rw [← sub_le_iff_le_add, le_div_iff₀ hkpos]
      nlinarith [mul_le_mul_of_nonneg_right hkn' (sub_nonneg.mpr hα₁.le)]
    · have hbound : ((n : ℝ) - ν) / k ≤ n := by
        apply (div_le_iff₀ hkpos).mpr
        nlinarith [mul_le_mul_of_nonneg_left hk₁' (Nat.cast_nonneg (α := ℝ) n)]
      have hlt : f k < (n : ℤ) + 1 := by
        apply Int.floor_lt.mpr
        push_cast
        linarith
      omega
  have hcount (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
      (shiftedFloorResidueCount n α ν r m : ℤ) =
        ∑ i ∈ Finset.range (n + 1), (A (r + i * m) - A (r + i * m + 1)) :=
    residueCount_eq_tailSum _ f hm hr hrm hf
  have hBsum (r : ℕ) :
      (∑ i ∈ Finset.range (n + 1), (B (r + i * m) - B (r + i * m + 1))) =
        ∑ i ∈ Finset.range (n + 1),
          (⌊((n : ℝ) - ν) / (r + i * m - α)⌋ -
            ⌊((n : ℝ) - ν) / (r + 1 + i * m - α)⌋) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [add_right_comm (r : ℝ) ((i : ℝ) * m) 1]
  constructor
  · have hsum₁ := hBsum 1
    norm_num only [Nat.cast_one] at hsum₁
    rw [← hsum₁, show (1 : ℤ) = (1 : ℕ) by norm_num, hcount 1 (by decide) (by omega)]
    have hnz (i : ℕ) : 2 ≤ 1 + (i + 1) * m := by
      have h := Nat.mul_le_mul_right m (show 1 ≤ i + 1 by omega)
      omega
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : (∑ i ∈ Finset.range n,
        (A (1 + (i + 1) * m) - A (1 + (i + 1) * m + 1))) =
        ∑ i ∈ Finset.range n, (B (1 + (i + 1) * m) - B (1 + (i + 1) * m + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA _ (hnz i), hA _ (by have := hnz i; omega)]
    rw [hrest]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.reduceAdd, hA₁, hA 2 (by decide)]
    have hB₁ : B 1 = ⌊((n : ℝ) - ν) / (1 - α)⌋ := by simp only [B, Nat.cast_one]
    rw [← hB₁]
    abel
  · intro r hr hrm
    rw [hcount r (by omega) hrm, ← hBsum r]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA _ (by omega), hA _ (by omega)]

end MetaMathlibExt
