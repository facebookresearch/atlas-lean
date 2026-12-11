/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Dyadic approximation of an ordered stochastic column -/

@[expose] public section
namespace ColumnQuant

/-- **Use differences of rounded cumulative endpoints as cell multiplicities.**
The table boundary $F(i)$ is the exact mass strictly before slot $i$. At precision $b$,
round the two scaled endpoints down separately. A repeated endpoint gives an empty cell.
Integer arithmetic records the counts before normalization.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.2, proof of Theorem 20.7, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The proof calls for dyadic
approximations; the endpoint rounding rule is supplied here. -/
def cell (b : Nat) (F : Nat → ℚ) (i : Nat) : ℤ := ⌊(2:ℚ)^b*F (i+1)⌋-⌊(2:ℚ)^b*F i⌋

private theorem telescopes (b : Nat) (F : Nat → ℚ) (i k : Nat) :
    (∑ j ∈ Finset.range k, cell b F (i+j)) = ⌊(2:ℚ)^b*F (i+k)⌋-⌊(2:ℚ)^b*F i⌋ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih]; simp [cell,Nat.add_assoc]

/-- **All contiguous blocks have error strictly below one grid unit.**
For a nondecreasing rational cumulative table starting at zero and ending at one at slot
$n$, the integer counts are nonnegative and sum to $2^b$ through slot $n-1$. For any
contiguous block, the scaled rounding error is a difference of two fractional parts, hence
has magnitude less than one, independently of how many cells the block contains.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.2, proof of Theorem 20.7, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves simultaneous interval
accuracy for the ordered approximation, rather than a bound for an entire circuit or an
assumption on arbitrary real gate descriptions. -/
theorem intervals (b n : Nat) (F : Nat → ℚ) (mono : Monotone F) (start : F 0 = 0)
    (stop : F n = 1) :
    (∀ i, 0 ≤ cell b F i) ∧ (∑ j ∈ Finset.range n, cell b F j) = (2:ℤ)^b ∧
    ∀ i k, |((∑ j ∈ Finset.range k, cell b F (i+j)):ℚ) - (2:ℚ)^b*(F (i+k)-F i)| < 1 := by
  refine ⟨fun i => sub_nonneg.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left
    (mono (Nat.le_succ i)) (by positivity))),?_,?_⟩
  · have grid : ⌊(2:ℚ)^b⌋ = (2:ℤ)^b := by
      norm_cast
    simpa [start,stop,grid] using telescopes b F 0 n
  · intro i k; rw [←Int.cast_sum,telescopes,Int.cast_sub,abs_lt]
    have a := Int.floor_le ((2:ℚ)^b*F (i+k)); have a' := Int.lt_floor_add_one ((2:ℚ)^b*F (i+k))
    have c := Int.floor_le ((2:ℚ)^b*F i); have c' := Int.lt_floor_add_one ((2:ℚ)^b*F i)
    constructor <;> linarith

end ColumnQuant
