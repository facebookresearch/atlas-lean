/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Turnout subsidies in a referendum with a quorum -/

@[expose] public section
namespace MathlibExt.GameTheory.QuorumOpponentWindow

/-- **Payoff of an opponent deciding whether to participate.** Two committed voters
support a proposal. Three ballots are needed for a valid result, and a tie rejects it.
The two remaining citizens both oppose it. Exactly one of them voting therefore passes
the proposal. Defeat is worth $b$ to each; voting has cost $c$ and subsidy $s$. A mixed
choice $x$ faces an independently mixed opponent with participation probability $y$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes aggregation
of ballots. The turnout quorum, benefits and participation subsidy are defined here. -/
def utility (b c s x y : ℝ) := b * (x * y + (1 - x) * (1 - y)) + (s - c) * x

/-- **Every prescribed open subsidy interval can force both opponents to lose.**
Given $0<L<H$, choose two positive voting costs and a common strictly positive value
of rejecting the proposal. Even restricting subsidies to exceed the cheaper voting
cost, the unique mixed equilibrium has both opponents abstaining
for subsidies below $L$, just the cheaper opponent voting between $L$ and $H$, and
both voting above $H$. At either boundary exactly one voter can mix freely. Thus the
proposal passes with certainty only in the middle as a unique outcome; either side
rejects it, and at each endpoint any passage probability between zero and one occurs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
rules. The subsidy window and all equilibrium choices at its boundaries are proved here. -/
theorem window (L H : ℝ) (pos : 0 < L) (sep : L < H) :
    let I := Set.Icc (0 : ℝ) 1
    ∃ b c d : ℝ, 0<b ∧ 0<c ∧ c<L ∧ c<d ∧ ∀ s x y : ℝ, c<s →
      c - s<0 ∧ ((x ∈ I ∧ y ∈ I ∧ (∀ u ∈ I, utility b c s u y≤utility b c s x y) ∧
          ∀ v ∈ I, utility b d s v x≤utility b d s y x) ↔ x ∈ I ∧ y ∈ I ∧
        (s<L → x=0) ∧ (L<s → x=1) ∧ (s<H → y=0) ∧ (H<s → y=1)) := by
  intro I; let b := L / 2; let c := L - b; let d := H + b
  have bp : 0<b := by dsimp [b]; linarith
  let slope := fun k s y : ℝ => s - k + b * (2 * y - 1)
  have delta k s u x y : utility b k s u y - utility b k s x y=(u - x) * slope k s y := by
    dsimp [utility, slope]; ring
  have response k s x y (hx : x ∈ I) :
      (∀ u ∈ I, utility b k s u y≤utility b k s x y) ↔
        (slope k s y<0 → x=0) ∧ (0<slope k s y → x=1) := by
    constructor
    · intro h; constructor
      · intro lt; by_contra ne
        have e := delta k s 0 x y
        have xp := lt_of_le_of_ne hx.1 (Ne.symm ne)
        nlinarith only [h 0 ⟨le_rfl, zero_le_one⟩, e, mul_neg_of_pos_of_neg xp lt]
      · intro lt; by_contra ne; have e := delta k s 1 x y
        nlinarith only [h 1 ⟨zero_le_one, le_rfl⟩, e,
          mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.2 ne)) lt]
    · rintro ⟨low, high⟩ u hu; have e := delta k s u x y
      rcases lt_trichotomy (slope k s y) 0 with a|a|a
      · rw [low a] at e ⊢; nlinarith only [e, mul_nonpos_of_nonneg_of_nonpos hu.1 a.le]
      · rw [a, mul_zero] at e; linarith only [e]
      · rw [high a] at e ⊢
        nlinarith only [e, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.2) a.le]
  have bounds s x y (hx : x ∈ I) (hy : y ∈ I) :
      s - L≤slope c s y ∧ slope d s x≤s - H := by
    dsimp [slope, c, d]; constructor <;> nlinarith only [mul_nonneg bp.le hy.1,
      mul_nonneg bp.le (sub_nonneg.mpr hx.2)]
  have first s : slope c s 0=s - L := by dsimp [slope, c]; ring
  have second s : slope d s 1=s - H := by dsimp [slope, d]; ring
  refine ⟨b, c, d, bp, by dsimp [c, b]; linarith, by dsimp [c]; linarith,
    by dsimp [c, d]; linarith, ?_⟩; intro s x y paid
  refine ⟨sub_neg.mpr paid, ?_⟩
  by_cases ix : x ∈ I <;> by_cases iy : y ∈ I <;> simp only [ix, iy, true_and, false_and]
  rw [response c s x y ix, response d s y x iy]; have v := bounds s x y ix iy
  constructor
  · rintro ⟨⟨a, b'⟩, e, f⟩; refine ⟨?_, fun h => b' (by linarith only [h, v.1]),
      fun h => e (by linarith only [h, v.2]), ?_⟩
    · intro h; apply a; rw [e (by linarith only [h, sep, v.2]), first]; linarith only [h]
    · intro h; apply f; rw [b' (by linarith only [h, sep, v.1]), second]; linarith only [h]
  · rintro ⟨a, b', e, f⟩; refine ⟨⟨fun h => a (by linarith only [h, v.1]), ?_⟩,
      ⟨?_, fun h => f (by linarith only [h, v.2])⟩⟩
    · intro h; apply b'; by_contra! no; rw [e (by linarith only [no, sep]), first] at h; linarith
    · intro h; apply e; by_contra! no; rw [b' (by linarith only [no, sep]), second] at h; linarith

end MathlibExt.GameTheory.QuorumOpponentWindow
