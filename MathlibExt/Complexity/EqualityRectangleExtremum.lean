/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic

/-! # The extremal signed rectangle for equality -/

@[expose] public section
namespace EqualRectangle

/-- **Sum the signs of equality entries on a rectangle.**
Rows and columns are indexed by the same alphabet. A diagonal entry contributes minus one
and an off-diagonal entry plus one. Uniform discrepancy divides the absolute sum by the
number of entries in the full communication matrix, not by the rectangle's own area.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.2.4, equation (1) and Example 12.12, p. 225,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the unnormalized rectangle
score with the sign convention reversed. -/
def score {A : Type*} [DecidableEq A] (s t : Finset A) : ℤ :=
  ∑ i ∈ s, ∑ j ∈ t, if i=j then -1 else 1

private theorem count {A : Type*} [DecidableEq A] (s t : Finset A) :
    score s t = (s.card:ℤ)*t.card-2*(s ∩ t).card := by
  have sign (i j : A) : (if i=j then -1 else 1 : ℤ) = 1-2*(if i=j then 1 else 0) := by
    split <;> norm_num
  simp only [score,sign,Finset.sum_sub_distrib,←Finset.mul_sum]
  have diag : (∑ i ∈ s, ∑ j ∈ t, (if i=j then 1 else 0 : ℤ)) = (s ∩ t).card := by
    simp
  rw [diag]; simp

/-- **The full square attains the maximum absolute discrepancy for at least three labels.**
For an alphabet of size $N\ge3$, every rectangle has absolute signed sum at most $N(N-2)$.
In the full rectangle there are $N$ negative entries among $N^2$, giving this value with
positive sign. Thus uniform normalized discrepancy is exactly $1-2/N$. This counts the
diagonal both as absent from the positive entries and as present among the negative entries.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.2.4, equation (1) and Example 12.12, p. 225,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The example proposes the full square
for a lower bound. The matching upper bound and normalization here use the actual sign counts. -/
theorem extremum {A : Type*} [Fintype A] [DecidableEq A] (h : 3 ≤ Fintype.card A) :
    let N : ℤ := Fintype.card A
    (∀ s t : Finset A, |score s t| ≤ N*(N-2)) ∧ score (Finset.univ : Finset A) Finset.univ =
      N*(N-2) := by
  intro N; have big : 3 ≤ N := by dsimp [N]; exact_mod_cast h
  constructor
  · intro s t; rw [count,abs_le]
    let a : ℤ := s.card; let b : ℤ := t.card; let c : ℤ := (s ∩ t).card
    have capS : a ≤ N := by dsimp [a,N]; exact_mod_cast Finset.card_le_univ s
    have capT : b ≤ N := by dsimp [b,N]; exact_mod_cast Finset.card_le_univ t
    have left : c ≤ a := by dsimp [c,a]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have right : c ≤ b := by
      dsimp [c,b]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have overlap : a+b ≤ N+c := by
      dsimp [a,b,c,N]; exact_mod_cast (show s.card+t.card ≤ Fintype.card A+(s ∩ t).card by
        have := Finset.card_union_add_card_inter s t; have := Finset.card_le_univ (s ∪ t); omega)
    have cn : 0 ≤ c := by dsimp [c]; positivity
    have prod := mul_le_mul left right cn (cn.trans left)
    change -(N*(N-2)) ≤ a*b-2*c ∧ a*b-2*c ≤ N*(N-2)
    constructor
    · nlinarith [sq_nonneg (c-1),mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ N-3 by omega)]
    · by_cases small : a ≤ 1
      · nlinarith [mul_le_mul_of_nonneg_right small (cn.trans right),mul_nonneg
          (show 0 ≤ N by omega) (show 0 ≤ N-3 by omega)]
      by_cases tiny : b ≤ 1
      · nlinarith [mul_le_mul_of_nonneg_left tiny (cn.trans left),mul_nonneg
          (show 0 ≤ N by omega) (show 0 ≤ N-3 by omega)]
      have ab := mul_le_mul (sub_le_sub_right capS 2) (sub_le_sub_right capT 2)
        (by omega : 0 ≤ b-2) (by omega : 0 ≤ N-2)
      nlinarith
  · rw [count]; simp [N]; ring

end EqualRectangle
