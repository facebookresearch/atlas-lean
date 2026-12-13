/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Two-date reservations with fair but correlated tie decisions -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoDateDuplicateBooking

/-- **Best response of a customer choosing one or both dates.** Two customers need
at least one appointment. Either single-date request is free; requesting both
costs $c$. Service is worth one regardless of how many appointments are won.
An uncontested request succeeds, each contested date is awarded fairly, and if
both double-book, either customer's probability of losing both draws is $h$.
The customer chooses the two single-date actions with probabilities $a,b$ and
the remaining mass on both; the opponent's single-date probabilities are $x,y$.
Only actions earning a largest payoff can receive positive probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definitions 4.3.4 and 4.3.5, p. 83, give
unilateral comparisons and mixed play. The reservation rule is specified here. -/
def reply (h c a b x y : ℝ) :=
  let A := (1 + y) / 2; let B := (1 + x) / 2; let D := 1 - h * (1 - x - y) - c
  0≤a ∧ 0≤b ∧ a + b≤1 ∧ (0<a → B≤A ∧ D≤A) ∧ (0<b → A≤B ∧ D≤B) ∧
    (a + b<1 → A≤D ∧ B≤D)

/-- **The threshold for eliminating every duplicate reservation is strict.**
For $0≤h≤1/2$ and any real charge $c$ (negative means a subsidy), no customer
double-books in any Nash equilibrium precisely when $c>\max(1/4,1/2-h)$. Giving
the customers opposite single dates always yields an equilibrium for nonnegative
fees. The critical fee lies between one quarter and one half. If $h>1/4$ and
$c=1/4$, every symmetric equilibrium has zero double bookings,
yet one customer can book both dates for certain while the other chooses the two
single dates equally often. Thus retaining the same fair lotteries on each date
need not leave the fee that rules out double booking unchanged.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definitions 4.3.4 and 4.3.5, p. 83, specify
the equilibrium concepts. The fee threshold and asymmetric boundary are derived here. -/
theorem threshold (h c : ℝ) (law : h ∈ Set.Icc 0 (1 / 2)) :
    let eq := fun fee a b x y => reply h fee a b x y ∧ reply h fee x y a b
    max (1 / 4) (1 / 2 - h) ∈ Set.Icc (1 / 4) (1 / 2) ∧
      ((∀ a b x y, eq c a b x y → a + b=1 ∧ x + y=1) ↔ max (1 / 4) (1 / 2 - h)<c) ∧
      (0≤c → eq c 1 0 0 1) ∧
        (1 / 4<h → (∀ a b, eq (1 / 4) a b a b → a=b ∧ a + b=1) ∧
          eq (1 / 4) 0 0 (1 / 2) (1 / 2)) := by
  intro eq
  have force f a b x y (r : reply h f a b x y) (dup : a + b<1) :
      f≤(x + y) * (1 / 4) + (1 - x - y) * (1 / 2 - h) := by
    obtain ⟨l, k⟩ := r.2.2.2.2.2 dup; linarith only [l, k]
  have both f (cheap : f≤1 / 2 - h) : eq f 0 0 0 0 := by
    have r : reply h f 0 0 0 0 := by norm_num [reply]; linarith
    exact ⟨r, r⟩
  have one f (l : 1 / 2 - h≤f) (u : f≤1 / 4) : eq f 0 0 (1 / 2) (1 / 2) := by
    constructor <;> norm_num [reply] <;> linarith
  refine ⟨⟨le_max_left .., max_le (by norm_num) (by linarith [law.1])⟩,⟨?_, ?_⟩, ?_, ?_⟩
  · intro all; by_contra! low
    rcases le_total c (1 / 2 - h) with l|r
    · have z := (all _ _ _ _ (both c l)).1; norm_num at z
    · by_cases cheap : c≤1 / 4
      · have z := (all _ _ _ _ (one c r cheap)).1; norm_num at z
      · exact (max_lt (lt_of_not_ge cheap) (lt_of_le_of_ne r (by
          intro e; have z := (all _ _ _ _ (both c e.ge)).1; norm_num at z))).not_ge low
  · intro expensive a b x y ⟨me, you⟩
    have no i j k l (r : reply h c i j k l) (o : reply h c k l i j) : i + j=1 := by
      by_contra ne; have du := lt_of_le_of_ne r.2.2.1 ne
      have cost := force _ _ _ _ _ r du
      have small := (max_lt_iff.mp expensive).1; have large := (max_lt_iff.mp expensive).2
      have strict : 0<(k + l) * (c - 1 / 4) + (1 - k - l) * (c - (1 / 2 - h)) := by
        rcases eq_or_lt_of_le o.2.2.1 with same|lt
        · rw [same]
          nlinarith only [same, small, congrArg (fun x : ℝ => x * (c - (1 / 2 - h))) same]
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg (add_nonneg o.1 o.2.1) (sub_nonneg.mpr small.le))
            (mul_pos (by linarith) (sub_pos.mpr large))
      nlinarith only [cost, strict]
    exact ⟨no _ _ _ _ me you, no _ _ _ _ you me⟩
  · intro nn; dsimp [eq, reply]; norm_num; linarith
  · intro linked; refine ⟨?_, one _ (by linarith) le_rfl⟩
    intro a b ⟨me, you⟩; constructor
    · rcases lt_trichotomy a b with l|e|r
      · have v := (me.2.2.2.2.1 (by linarith [me.1])).1; linarith
      · exact e
      · have v := (me.2.2.2.1 (by linarith [me.2.1])).1; linarith
    · by_contra ne; have du := lt_of_le_of_ne me.2.2.1 ne
      have cost := force _ _ _ _ _ me du
      nlinarith only [cost, mul_pos (show 0<1 - a - b by linarith) (show 0<h - 1 / 4 by linarith)]

end MathlibExt.GameTheory.TwoDateDuplicateBooking
