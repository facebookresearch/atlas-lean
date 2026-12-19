/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Releasing one reservation: parallel versus serial offers -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.StandbySolicitationDelay

/-- **Expected release cost for two one-shot offers or one common call.** The
carrier needs one seat released. Each passenger accepts an offer at least as large
as its release cost, independently uniform on $[0,1]$. A compulsory release costs
$5/4$. In a simultaneous call both see price $a$; if both volunteer only one is
paid. In a serial call the second passenger sees $b$ only after the first declines,
and reaching that second call costs $d$ regardless of its outcome. No passenger
can wait for another offer. Prices range from zero to one, both included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares payoffs.
The one-shot release decisions and carrier costs are specified here. -/
def cost (serial : Bool) (d a b : ℝ) := if serial then
  a ^ 2 + (1 - a) * (d + b ^ 2 + (1 - b) * 5 / 4) else a * (1 - (1 - a) ^ 2) + (1 - a) ^ 2 * 5 / 4

/-- **A small delay cost switches the cheapest way to release one seat.** For
nonnegative delay cost, the best common simultaneous offer is uniquely $1/2$ and
costs $11/16$ in expectation. In serial solicitation the first offer is the smaller
of one and $(d+55/64)/2$. Any reached second offer must be $5/8$; if the first
offer is one its unissued successor is arbitrary. The optimized serial procedure
is strictly cheaper than simultaneous solicitation below $73/64-\sqrt{5}/2$,
ties it at that charge, and is strictly more expensive above it. The comparison
includes delay charges large enough to make the second call unreachable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
choices. The cost comparison and equality cases are derived here. -/
theorem methods (d : ℝ) (delay : 0 ≤ d) :
    let I := Set.Icc (0 : ℝ) 1; let w := d + 55 / 64; let A := min 1 (w / 2)
    let S := cost true d A (5 / 8); let K := 73 / 64 - Real.sqrt 5 / 2
    A ∈ I ∧ (∀ a ∈ I, 11 / 16≤cost false d a 0 ∧ (cost false d a 0=11 / 16 ↔ a=1 / 2)) ∧
      (∀ a ∈ I,∀ b ∈ I, S≤cost true d a b ∧ (cost true d a b=S ↔ a=A ∧ (a=1 ∨ b=5 / 8))) ∧
      0<K ∧ (S<11 / 16 ↔ d<K) ∧ (S=11 / 16 ↔ d=K) ∧ (11 / 16<S ↔ K<d) := by
  intro I w A S K; have wp : 0<w := by dsimp [w]; linarith only [delay]
  have small : A ∈ I := ⟨le_min zero_le_one (by positivity), min_le_left ..⟩
  have second a b : cost true d a b= a ^ 2 + (1 - a) * w + (1 - a) * (b - 5 / 8) ^ 2 := by
    dsimp [cost, w]; ring
  have value : S=A ^ 2 + (1 - A) * w := by dsimp only [S]; rw [second]; ring
  have root := Real.sq_sqrt (show (0 : ℝ)≤5 by norm_num); have rn := Real.sqrt_nonneg (5 : ℝ)
  have kp : 0<K := by dsimp [K]; nlinarith only [root, sq_nonneg (Real.sqrt 5 - 73 / 32)]
  refine ⟨small, ?_, ?_, kp, ?_⟩
  · intro a ha
    have eq : cost false d a 0 - 11 / 16=(a - 1 / 2) ^ 2 * (9 / 4 - a) := by dsimp [cost]; ring
    have p : 0<9 / 4 - a := by linarith only [ha.2]
    refine ⟨by linarith only [eq, mul_nonneg (sq_nonneg (a - 1 / 2)) p.le], ?_, ?_⟩
    · intro hit; by_contra no
      linarith only [eq, hit, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr no)) p]
    · rintro rfl; norm_num [cost]
  · intro a ha b _; have nn := mul_nonneg (sub_nonneg.mpr ha.2) (sq_nonneg (b - 5 / 8))
    have cross : 0≤(a - A) * (2 * A - w) := by
      rcases le_total 1 (w / 2) with hi|lo
      · rw [show A=1 from min_eq_left hi]; exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr ha.2) (by linarith only [hi])
      · rw [show A=w / 2 from min_eq_right lo]; nlinarith
    have gap : cost true d a b - S=
        (a - A) ^ 2 + (a - A) * (2 * A - w) + (1 - a) * (b - 5 / 8) ^ 2 := by
      rw [second, value]; ring
    refine ⟨by linarith only [gap, nn, cross, sq_nonneg (a - A)], ?_, ?_⟩
    · intro hit; have one : a=A := by nlinarith only [hit, gap, nn, cross, sq_nonneg (a - A)]
      refine ⟨one, ?_⟩; by_cases full : a=1
      · exact Or.inl full
      right; by_contra no; have pos := mul_pos (sub_pos.mpr (lt_of_le_of_ne ha.2 full))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr no))
      nlinarith only [hit, gap, cross, pos, sq_nonneg (a - A)]
    · rintro ⟨one, h⟩; rw [one]; rcases h with hi|lo
      · have eq : A=1 := one.symm.trans hi; rw [second, value, eq]; ring
      · rw [second, value, lo]; ring
  · have rp := Real.sqrt_pos.2 (show (0 : ℝ)<5 by norm_num)
    rcases le_total 1 (w / 2) with h | h
    · have aa : A=1 := min_eq_left h; rw [aa] at value; norm_num at value
      have cmp : K<d := by dsimp [K]; dsimp [w] at h; linarith only [rp, h]
      rw [value]; norm_num; exact ⟨cmp.le, cmp.ne', cmp⟩
    · have aa : A=w / 2 := min_eq_right h; rw [aa] at value
      let R := (2 - w + Real.sqrt 5 / 2) / 4
      have pos : 0<R := by dsimp [R]; linarith only [h, rp]
      have eq : S - 11 / 16=(d - K) * R := by
        dsimp [R, K, w] at value ⊢; nlinarith only [value, root]
      constructor
      · constructor <;> intro lt
        · by_contra no; linarith only [eq, lt, mul_nonneg (sub_nonneg.mpr (not_lt.mp no)) pos.le]
        · linarith only [eq, mul_neg_of_neg_of_pos (sub_neg.mpr lt) pos]
      constructor
      · rw [← sub_eq_zero, eq, mul_eq_zero]; simp [pos.ne', sub_eq_zero]
      · constructor <;> intro lt
        · by_contra no
          linarith only [eq, lt, mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (not_lt.mp no)) pos.le]
        · linarith only [eq, mul_pos (sub_pos.mpr lt) pos]

end MathlibExt.GameTheory.StandbySolicitationDelay
