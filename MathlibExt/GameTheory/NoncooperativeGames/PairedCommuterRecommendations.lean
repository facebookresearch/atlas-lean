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

/-! # Comparing route notices before sharing a deviation -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedCommuterRecommendations
open Finset

/-- **Gain from a same-road pair sending one member to the other road.** There
are $n≥2$ unit commuters and two roads with delay equal to their respective loads.
A mediator chooses a load and shuffles labels uniformly. Fix an ordered pair of
commuters. If both have been sent to a named road with load $k$, one moves and one
stays. Their combined travel saving is $2k-n$. Multiply it by $k(k-1)$, omitting
the common probability denominator $n(n-1)$. Randomizing which member moves splits
the expected saving equally. All other pairs of notices are obeyed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns mixed
choices. The two-person consultation and travel comparison are defined here. -/
def gain (n k : ℕ) : ℝ := (k : ℝ) * (k - 1) * (2 * k - n)

/-- **Consultation by two co-recommended commuters rules out all imbalance.**
For any finite lottery over feasible loads with nonnegative masses summing to one,
both same-road pair deviations are unprofitable precisely when the two roads have
equal loads at every positive-mass state. No symmetry between roads is needed.
Indeed the better of the two gains, in the unnormalized units above, is at least
$(n-1)/2$ times the expected squared imbalance. For an odd population of at least
three, even placing all mass on one nearest-even split gives recommendations that
no single commuter wants to disobey but some pair strictly wants to change.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes random
profiles. The necessary-and-sufficient pair test is established here. -/
theorem consultation {I : Type*} [Fintype I] (n : ℕ) (many : 2 ≤ n)
    (k : I → ℕ) (room : ∀ i, k i ≤ n) (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (law : ∑ i, w i = 1) :
    let A := ∑ i, w i * gain n (k i); let B := ∑ i, w i * gain n (n - k i)
    let D := ∑ i, w i * (2 * (k i : ℝ) - n) ^ 2
    ((n : ℝ) - 1) * D / 2≤max A B ∧ ((A≤0 ∧ B≤0) ↔ ∀ i, 0<w i → 2 * k i=n) ∧
      (Odd n → 0<max A B) ∧ ∀ m : ℕ, 0<m → n=2 * m + 1 →
        m≤n - m + 1 ∧ n - m≤m + 1 ∧ 0<gain n (n - m) := by
  intro A B D; have big : 1<(n : ℝ) := by exact_mod_cast (show 1<n by omega)
  have split i : gain n (k i) + gain n (n - k i)=((n : ℝ) - 1) * (2 * (k i : ℝ) - n) ^ 2 := by
    dsimp [gain]; rw [Nat.cast_sub (room i)]; ring
  have sum : A + B=((n : ℝ) - 1) * D := by
    dsimp [A, B, D]; rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl
    intro i _; nlinarith only [congrArg (w i*·) (split i)]
  have cert : ((n : ℝ) - 1) * D / 2≤max A B := by
    linarith only [sum, le_max_left A B, le_max_right A B]
  have positive i (wi : 0<w i) (unequal : 2 * k i≠n) : 0<D := by
    have ne : 2 * (k i : ℝ)≠n := by exact_mod_cast unequal
    have h := single_le_sum (f := fun j => w j * (2 * (k j : ℝ) - n) ^ 2)
      (fun j _ => mul_nonneg (nn j) (sq_nonneg _)) (mem_univ i)
    exact (mul_pos wi (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))).trans_le h
  have check : (A≤0 ∧ B≤0) ↔ ∀ i, 0<w i → 2 * k i=n := by
    constructor
    · rintro ⟨a, b⟩ i wi; by_contra ne
      nlinarith only [sum, a, b, mul_pos (sub_pos.mpr big) (positive i wi ne)]
    · intro even
      have zero i : w i * gain n (k i)=0 ∧ w i * gain n (n - k i)=0 := by
        rcases eq_or_lt_of_le (nn i) with z|pos
        · rw [← z]; simp
        · have e : 2 * (k i : ℝ)=n := by exact_mod_cast even i pos
          dsimp [gain]; rw [Nat.cast_sub (room i)]; constructor <;> rw [← e] <;> ring
      exact ⟨le_of_eq (sum_eq_zero (fun i _ => (zero i).1)),
        le_of_eq (sum_eq_zero (fun i _ => (zero i).2))⟩
  refine ⟨cert, check, ?_, ?_⟩
  · rintro ⟨j, odd⟩; by_contra! no
    have even := check.1 (max_le_iff.mp no)
    have each i : w i=0 := by
      by_contra ne; have eq := even i (lt_of_le_of_ne (nn i) (Ne.symm ne)); omega
    have zero := sum_eq_zero (s := (univ : Finset I)) (fun i _ => each i); linarith only [zero, law]
  · rintro m pos rfl; refine ⟨by omega, by omega, ?_⟩
    rw [show 2 * m + 1 - m=m + 1 by omega]; dsimp [gain]; push_cast
    have a : (0 : ℝ)<m := by exact_mod_cast pos
    ring_nf; positivity

end MathlibExt.GameTheory.PairedCommuterRecommendations
