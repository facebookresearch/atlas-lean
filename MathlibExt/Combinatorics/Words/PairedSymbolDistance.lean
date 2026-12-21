/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Hamming distortion when bit positions are grouped in pairs -/

@[expose] public section
namespace PairedDistance

/-- **Hamming counts before and after grouping two bits into one symbol.**
Each index names two physical bit coordinates. The first result counts mismatched bits;
the second counts indices where the pair differs in at least one component. In particular
neither count is normalized by its block length.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §17.5.2, Definition 17.16, p. 333 and Chapter 17 exercises, Exercise 8, p. 349,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This specifies the two alphabets in the
exercise with no rounding of word lengths. -/
def counts {I : Type*} [Fintype I] (x y : I → Bool × Bool) : Nat × Nat :=
  (∑ i, (((x i).1 != (y i).1).toNat + ((x i).2 != (y i).2).toNat),
   ∑ i, (x i != y i).toNat)

/-- **The bit count exceeds the symbol count by exactly the doubly changed pairs.**
For any words indexed by the same finite set of pairs, count separately the positions where
both components differ. Adding this correction to the grouped distance gives the raw bit
distance.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §17.5.2, Definition 17.16, p. 333 and Chapter 17 exercises, Exercise 8, p. 349,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise requests a comparison of
distances; the exact overlap correction is proved here. -/
theorem correction {I : Type*} [Fintype I] (x y : I → Bool × Bool) :
    (counts x y).1 = (counts x y).2 +
      ∑ i, (((x i).1 != (y i).1) && ((x i).2 != (y i).2)).toNat := by
  have cell : ∀ u v : Bool × Bool, (u.1 != v.1).toNat + (u.2 != v.2).toNat =
      (u != v).toNat + ((u.1 != v.1) && (u.2 != v.2)).toNat := by decide
  simp only [counts,←Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => cell _ _)

/-- **Grouped relative distance lies between bit relative distance and twice that distance.**
For a nonempty word of $m$ pairs, normalize symbol count by $m$ and bit count by $2m$.
Both bounds are sharp: toggling both components of every pair leaves relative distance
unchanged; toggling just the first component doubles it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §17.5.2, Definition 17.16, p. 333 and Chapter 17 exercises, Exercise 8, p. 349,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Definition 17.16 gives the normalized
Hamming distance, here applied to each alphabet; Exercise 8 asks to compare distances under the
obvious conversion between binary and four-symbol words, including an example where the distance
changes by a factor of 2. Definition 17.16 normalizes each alphabet by its own length, so in the
second witness the four-symbol relative distance is twice the binary one. -/
theorem distortion {I : Type*} [Fintype I] [Nonempty I] (x y : I → Bool × Bool) :
    let m : ℚ := Fintype.card I
    let b := (counts x y).1/(2*m)
    let s := (counts x y).2/m
    b ≤ s ∧ s ≤ 2*b ∧
    counts (fun _ : I => (false,false)) (fun _ => (true,true)) = (2*Fintype.card I,Fintype.card I) ∧
    counts (fun _ : I => (false,false)) (fun _ => (true,false)) =
      (Fintype.card I,Fintype.card I) := by
  intro m b s
  have d := correction x y
  have cell : ∀ u v : Bool × Bool, ((u.1 != v.1) && (u.2 != v.2)).toNat ≤
      (u != v).toNat := by decide
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cell (x i) (y i))
  change _ ≤ (counts x y).2 at le
  have lo : ((counts x y).2:ℚ) ≤ (counts x y).1 := by
    exact_mod_cast (show (counts x y).2 ≤ (counts x y).1 by omega)
  have hi : ((counts x y).1:ℚ) ≤ 2*(counts x y).2 := by
    exact_mod_cast (show (counts x y).1 ≤ 2*(counts x y).2 by omega)
  have pos : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := I)
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [b,s]; rw [div_le_div_iff₀ (by positivity) pos]
    nlinarith [mul_le_mul_of_nonneg_right hi pos.le]
  · dsimp [b,s]; rw [←mul_div_assoc,div_le_div_iff₀ pos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right lo pos.le]
  · simp [counts,Nat.mul_comm]
  · simp [counts]

end PairedDistance
