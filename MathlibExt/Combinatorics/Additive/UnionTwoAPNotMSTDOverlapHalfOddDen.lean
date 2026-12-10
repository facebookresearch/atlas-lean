/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions
import MathlibExt.Combinatorics.Additive.HalfIntegerProgressions
import MathlibExt.Combinatorics.Additive.RealProgressionFinsetFacts
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapLargeDiff
import Mathlib.Tactic.Linarith

/-!
# An interval and an overlapping half-integer-start progression with large step

For $n \ge 3$, $m \ge 2$, and natural numbers $s_1,s_2,p_2,q_2$ with $q_2$ odd, let
$x = s_1 + 1/2$ and $d = s_2 + p_2/q_2$. If $x < n - 1 < d$, the union of the first $n$
nonnegative integers with the $m+1$ terms of the progression starting at $x$ with step $d$
is not sum-dominant. When $p_2=0$, the same integer step has a positive-numerator
representation $(s_2-1)+q_2/q_2$, since the step bound implies $s_2>0$.

We count the positive interval differences and, for each $1 \le j \le m$, the differences
from $x+jd$ to the interval and to $x$ itself. The latter groups lie in disjoint intervals
of width $n-1$. Reflecting these positive differences gives the required difference-set bound.

## References

* Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions with
  Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, pp. 1–24,
  Lemma 23, pp. 22–23, using Lemma 22 on p. 22.
  https://math.colgate.edu/~integers/aa58/aa58.pdf
* We use `add_mul_not_mem_nat_of_half` from `HalfIntegerProgressions` and the counts
  `signed_card_le` and `sum_card_le` from `UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapLargeDiff`.
-/

namespace MetaMathlibExt

open scoped Pointwise

/-- **Interval plus progression with half-integer start and odd-denominator step is not MSTD.**
Let $I_n = \{0, 1, \dots, n - 1\}$ and $J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$, as finite
sets of reals. Let $n \ge 3$, $m \ge 2$, $s_1$, $s_2$ and $p_2$ be natural numbers and $q_2$ an
odd natural number, and let $x = s_1 + 1/2$ and $d = s_2 + p_2/q_2$. If $x < n - 1 < d$, then
$I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 23
(`integers-2026-A58-lem-23`). -/
public theorem not_isMSTDSet_intervalAP_overlap_half_odd_den (n m : ℕ) (x d : ℝ)
    (s₁ s₂ p₂ q₂ : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hq₂ : Nat.Coprime 2 q₂) (hx : x = s₁ + 1 / 2) (hd : d = s₂ + (p₂ : ℝ) / q₂)
    (hx₁ : x < (n : ℝ) - 1) (hdn : (n : ℝ) - 1 < d) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  classical
  let I := realIntervalSet n
  let A := I ∪ realAPSet x m d
  let P := I.erase 0
  let B := insert x I
  let row (j : ℕ) := B.image fun y => x + j * d - y
  let J := Finset.Icc 1 m
  let R := J.biUnion row
  have hx₀ : 0 < x := by rw [hx]; positivity
  have hd₀ : 0 < d := by linarith only [hx₀, hx₁, hdn]
  have hnot := add_mul_not_mem_nat_of_half x d s₁ s₂ p₂ q₂ hq₂ hx hd
  have hzero : 0 ∈ I := mem_realIntervalSet.mpr ⟨0, by omega, Nat.cast_zero⟩
  have hAP (j : ℕ) (hj : j ≤ m) : x + j * d ∈ A :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
  have hxA : x ∈ A := by simpa using hAP 0 (Nat.zero_le m)
  have hPcard : P.card = n - 1 := by
    rw [Finset.card_erase_of_mem hzero, card_realIntervalSet]
  have hxI : x ∉ I := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_realIntervalSet.mp h
    exact hnot 0 ⟨i, by simpa using hi⟩
  have hrowCard (j : ℕ) : (row j).card = n + 1 := by
    change (B.image (fun y => x + j * d - y)).card = _
    rw [Finset.card_image_of_injective _ sub_right_injective,
      Finset.card_insert_of_notMem hxI, card_realIntervalSet]
  have hindex {i : ℕ} (hi : i < n) : (i : ℝ) ≤ (n : ℝ) - 1 := by
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hi)
    linarith only [this]
  have hrow (j : ℕ) {z : ℝ} (hz : z ∈ row j) :
      x + j * d - ((n : ℝ) - 1) ≤ z ∧ z ≤ x + j * d := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain rfl | hy := Finset.mem_insert.mp hy
    · exact ⟨by linarith only [hx₁], by linarith only [hx₀]⟩
    · obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp hy
      exact ⟨sub_le_sub_left (hindex hi) _, sub_le_self _ (Nat.cast_nonneg i)⟩
  have hstep {j : ℕ} (hj : j ∈ J) : d ≤ j * d := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hj' hd₀.le
  have hrowDisjoint {i j : ℕ} (hij : i < j) : Disjoint (row i) (row j) := by
    refine Finset.disjoint_left.mpr fun z hzi hzj => ?_
    have hgap : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hgap := mul_le_mul_of_nonneg_right hgap hd₀.le
    rw [add_mul, one_mul] at hgap
    linarith only [(hrow i hzi).2, (hrow j hzj).1, hgap, hdn]
  have hRcard : R.card = m * (n + 1) := by
    rw [Finset.card_biUnion]
    · simp [hrowCard, J, Nat.card_Icc]
    · intro i _ j _ hij
      exact (lt_or_gt_of_ne hij).elim hrowDisjoint (fun h => (hrowDisjoint h).symm)
  have hPR : Disjoint P R := by
    refine Finset.disjoint_left.mpr fun z hzP hzR => ?_
    obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp (Finset.mem_of_mem_erase hzP)
    obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hzR
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hz
    obtain rfl | hy := Finset.mem_insert.mp hy
    · linarith only [heq, hindex hi, hstep hj, hdn]
    · obtain ⟨k, _, rfl⟩ := mem_realIntervalSet.mp hy
      apply hnot j
      exact ⟨i + k, by push_cast; linarith only [heq]⟩
  have hsub : P ∪ R ⊆ A - A := by
    intro z hz
    obtain hz | hz := Finset.mem_union.mp hz
    · exact Finset.mem_sub.mpr ⟨z, Finset.mem_union_left _ (Finset.mem_of_mem_erase hz),
        0, Finset.mem_union_left _ hzero, sub_zero _⟩
    · obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      have hyA : y ∈ A := (Finset.mem_insert.mp hy).elim (fun h => h ▸ hxA)
        (Finset.mem_union_left _)
      exact Finset.mem_sub.mpr ⟨_, hAP j (Finset.mem_Icc.mp hj).2, _, hyA, rfl⟩
  have hpos : ∀ z ∈ P ∪ R, 0 < z := by
    intro z hz
    obtain hz | hz := Finset.mem_union.mp hz
    · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp (Finset.mem_of_mem_erase hz)
      exact lt_of_le_of_ne (Nat.cast_nonneg i) (Finset.ne_of_mem_erase hz).symm
    · obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
      linarith only [(hrow j hz).1, hstep hj, hx₀, hdn]
  have hdiff := signed_card_le A (P ∪ R) (Finset.mem_union_left _ hzero) hsub hpos
  rw [Finset.card_union_of_disjoint hPR, hPcard, hRcard] at hdiff
  have hsum := sum_card_le n m x d
  have hmul : 2 * n ≤ n * m := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left n hm
  change ¬ (A - A).card < (A + A).card
  change (A + A).card ≤ _ at hsum
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm m n] at hdiff hsum
  omega

end MetaMathlibExt
