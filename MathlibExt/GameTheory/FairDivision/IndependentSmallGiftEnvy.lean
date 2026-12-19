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

/-! # Pairwise independence and an indivisible heirloom -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.IndependentSmallGiftEnvy
open Finset

/-- **Envy in an anonymous inheritance draw.** Two heirs value one heirloom at $n$ and
$n$ small gifts at one each. In a state where the first heir receives $j$ small gifts
($0≤j≤n$) and receives the heirloom if the Boolean flag is true, the larger bundle
exceeds the smaller by the amount below. Conditional on the count, the small gifts
are assigned by a uniform shuffle; their identities do not affect the bundle values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, discusses dividing
joint value. The gift sizes and shuffle lottery are specified here. -/
def envy (n j : ℕ) (first : Bool) : ℝ := if first then 2 * (j : ℝ) else 2 * ((n : ℝ) - j)

/-- **Even pairwise-independent small gifts can force a large envy bill.** Let $k$ be
a positive integer and $n=4k^2$. Among finite count lotteries with nonnegative state
probabilities totaling one, counts from zero to $n$ and a fair heirloom, require each
small gift to be fair and each pair of distinct small gifts to be independent. Under
uniform conditional shuffling these last two requirements say the expected count is
$n/2$ and the expected number of ordered pairs received is $n(n-1)/4$. Expected envy
is at least $n-2k$. Equality forces the small-gift imbalance to have magnitude $2k$
in every positive-probability state. The bound is attainable with two equally likely
counts, giving the heirloom to the heir with fewer small gifts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares shares of a
joint award. The pairwise fairness constraint and its sharp envy cost are derived here. -/
theorem floorEnvy (k : ℕ) (live : 0 < k) :
    let n := 4 * k ^ 2; let r : ℝ := 2 * k
    let fair := fun {I : Type} [Fintype I] (p : I → ℝ) (x : I → ℕ) (b : I → Bool) =>
      (∀ i, 0≤p i ∧ x i≤n) ∧ (∑ i, p i)=1 ∧ (∑ i, if b i then p i else 0)=1 / 2 ∧
        (∑ i, p i * (x i : ℝ))=(n : ℝ) / 2 ∧
        (∑ i, p i * (x i : ℝ) * ((x i : ℝ) - 1))=(n : ℝ) * (n - 1) / 4
    (∀ {I : Type} [Fintype I] (p : I → ℝ) (x : I → ℕ) (b : I → Bool), fair p x b →
      let E := ∑ i, p i * envy n (x i) (b i)
      (n : ℝ) - r≤E ∧ (E=(n : ℝ) - r → ∀ i, 0<p i → |2 * (x i : ℝ) - n|=r)) ∧
      ∃ x : Fin 2 → ℕ,∃ b : Fin 2 → Bool, fair (fun _ => 1 / 2) x b ∧
        (∑ i : Fin 2, (1 / 2) * envy n (x i) (b i))=(n : ℝ) - r := by
  classical
  intro n r fair; have kp : 0<(k : ℝ) := by exact_mod_cast live
  have rp : 0<r := by dsimp [r]; positivity
  have sq : (n : ℝ)=r ^ 2 := by dsimp [n, r]; push_cast; ring
  constructor
  · intro I _ p x b h E; obtain ⟨hx, total, _, mean, pairs⟩ := h
    let y := fun i => 2 * (x i : ℝ) - n
    have pt i : p i * (y i) ^ 2=4 * (p i * (x i : ℝ) * ((x i : ℝ) - 1))+
        (4 - 4 * (n : ℝ)) * (p i * (x i : ℝ)) + (n : ℝ) ^ 2 * p i := by dsimp [y]; ring
    have second : (∑ i, p i * (y i) ^ 2)=r ^ 2 := by
      rw [sum_congr rfl (fun i _ => pt i)]
      simp only [sum_add_distrib,← mul_sum, total, mean, pairs]
      nlinarith only [sq]
    let loss := fun i => p i * (|y i|-r) ^ 2
    have nl i : 0≤loss i := mul_nonneg (hx i).1 (sq_nonneg _)
    have each i : loss i≤p i * (y i) ^ 2 + 2 * r * (p i * envy n (x i) (b i))+
        (r ^ 2 - 2 * r * n) * p i := by
      have lower : (n : ℝ)-|y i|≤envy n (x i) (b i) := by
        dsimp [envy]; cases b i <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          dsimp [y] <;> linarith only [le_abs_self (2 * (x i : ℝ) - n),
            neg_le_abs (2 * (x i : ℝ) - n)]
      have z := mul_le_mul_of_nonneg_left lower (mul_nonneg (hx i).1 (show 0≤2 * r by linarith))
      dsimp [loss]; nlinarith only [z, congrArg (fun t => p i * t) (sq_abs (y i))]
    have sum := sum_le_sum (s := univ) (fun i _ => each i)
    simp only [sum_add_distrib,← mul_sum, total, mul_one] at sum
    rw [second] at sum; change (∑ i, loss i)≤_ + 2 * r * E + _ at sum
    have nonneg := sum_nonneg (s := univ) (fun i _ => nl i)
    refine ⟨?_, ?_⟩
    · by_contra! no; nlinarith only [sum, nonneg, mul_pos rp (sub_pos.mpr no)]
    · intro eq i pos; have bd := single_le_sum (fun j _ => nl j) (mem_univ i)
      by_contra ne; have z : 0<loss i := mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
      rw [eq] at sum; nlinarith only [sum, bd, z]
  · let lo := 2 * k ^ 2 - k; let hi := 2 * k ^ 2 + k
    have le : k≤2 * k ^ 2 := by
      have t := Nat.mul_le_mul_left k (show 1≤k by omega); nlinarith only [t]
    have low : (lo : ℝ)=2 * (k : ℝ) ^ 2 - k := by dsimp [lo]; rw [Nat.cast_sub le]; push_cast; ring
    have high : (hi : ℝ)=2 * (k : ℝ) ^ 2 + k := by dsimp [hi]; push_cast; ring
    let x : Fin 2 → ℕ := fun i => if i=0 then lo else hi
    let b : Fin 2 → Bool := fun i => decide (i=0)
    refine ⟨x, b,⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp [x, lo, hi, n] <;> omega
    all_goals simp [x, b, Fin.sum_univ_two, envy, low, high, n, r]
    all_goals ring

end MathlibExt.GameTheory.IndependentSmallGiftEnvy
