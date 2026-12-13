/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Ranking insured assets as a common payout floor moves -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.InsuredAuctionSwitches
open Finset

/-- **Valuation in equally weighted two-state project blocks under a common floor.**
In each of $n$ equally likely blocks a bidder's asset yields one of two public real
returns with equal probability. A guarantee raises each realized return to at least
the common strike $s$ before averaging. The expression below sums the two protected
returns across blocks; dividing by $2n$ for positive $n$ gives the expected value.
This common normalization does not affect the ranking of the two bidders.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, describes a sale
with a reserve. The distinct guarantee on asset payouts is specified here. -/
def quote (n : ℕ) (a b : ℕ → ℝ) (s : ℝ) := ∑ i ∈ range n, (max s (a i) + max s (b i))

/-- **The winning insured asset at successive strikes can follow any prescribed pattern.**
For any positive number $n$ of blocks and any designation of a winner in each block,
two public tables of nonnegative asset returns exist. They have identical mean returns
before insurance. At every even strike from zero through $2n$ their valuations agree;
at each intervening odd strike the designated bidder strictly leads. More precisely,
at any real strike within block $i$'s interval $[2i,2i+2]$, the difference in summed
protected payoffs has the designated sign and magnitude equal to the distance to the
nearer endpoint. Both tables use two equally weighted states per block. The comparison
is between values; it does not posit an equilibrium of an auction with private types.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, concerns a reserve
on bidding. The payout-floor comparison and its arbitrary reversals are proved here. -/
theorem switches (m : ℕ) (want : ℕ → Bool) :
    let n := m + 1
    ∃ a b A B : ℕ → ℝ, (∀ i<n, 0≤a i ∧ 0≤b i ∧ 0≤A i ∧ 0≤B i) ∧
      (∑ i ∈ range n, (a i + b i))=(∑ i ∈ range n, (A i + B i)) ∧
      (∀ j≤n, quote n a b (2 * j)=quote n A B (2 * j)) ∧
      ∀ i<n,∀ s ∈ Set.Icc (2 * (i : ℝ)) (2 * i + 2),
        quote n a b s - quote n A B s=
          (if want i then 1 else -1) * min (s - 2 * i) (2 * i + 2 - s) := by
  classical
  intro n
  let l := fun i : ℕ => 2 * (i : ℝ); let c := fun i => l i + 1; let h := fun i => l i + 2
  let a := fun i => if want i then l i else c i
  let b := fun i => if want i then h i else c i
  let A := fun i => if want i then c i else l i
  let B := fun i => if want i then c i else h i
  let dif := fun s i => max s (a i) + max s (b i) - (max s (A i) + max s (B i))
  have delta s i : dif s i=(if want i then 1 else -1)*
      (max s (l i) + max s (h i) - 2 * max s (c i)) := by
    dsimp [dif, a, b, A, B]; cases want i <;> simp <;> ring
  have outside s i (away : s≤l i ∨ h i≤s) : dif s i=0 := by
    rw [delta]; suffices z : max s (l i) + max s (h i) - 2 * max s (c i)=0 by rw [z, mul_zero]
    rcases away with le|ge
    · dsimp [h, c]
      rw [max_eq_right le, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · dsimp [h, c] at *
      rw [max_eq_left (by linarith), max_eq_left ge, max_eq_left (by linarith)]; ring
  have eq s : quote n a b s - quote n A B s=∑ i ∈ range n, dif s i := by
    dsimp [quote, dif]; rw [sum_sub_distrib]
  refine ⟨a, b, A, B, ?_, ?_, ?_, ?_⟩
  · intro i _; dsimp [a, b, A, B, c, h, l]
    have z : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    cases want i <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · apply sum_congr rfl; intro i _; dsimp [a, b, A, B, c, h]; cases want i <;> simp <;> ring
  · intro j _; apply sub_eq_zero.mp; rw [eq]; apply sum_eq_zero; intro i _; apply outside
    rcases le_or_gt j i with ji|ij
    · left; dsimp [l]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast ji) (by norm_num)
    · right; dsimp [h, l]; have v : (i : ℝ) + 1≤j := by exact_mod_cast (show i + 1≤j by omega)
      linarith only [v]
  · intro i hi s hs; rw [eq, sum_eq_single i]; rotate_left
    · intro j _ ne; apply outside; rcases lt_or_gt_of_ne ne with ji|ij
      · right; dsimp [h, l]; have v : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
        linarith only [v, hs.1]
      · left; dsimp [l]; have v : (i : ℝ) + 1≤j := by exact_mod_cast (show i + 1≤j by omega)
        linarith only [v, hs.2]
    · simp [hi]
    · rw [delta]; congr 1; change _=min (s - l i) (h i - s)
      have a : l i≤s := hs.1; have b : s≤h i := hs.2
      rw [max_eq_left a, max_eq_right b]; rcases le_or_gt s (c i) with low|up
      · rw [max_eq_right low, min_eq_left (by dsimp [h, c] at *; linarith only [low])]
        dsimp [h, c]; ring
      · rw [max_eq_left up.le, min_eq_right (by dsimp [h, c] at *; linarith only [up])]
        dsimp [h]; ring

end MathlibExt.GameTheory.InsuredAuctionSwitches
