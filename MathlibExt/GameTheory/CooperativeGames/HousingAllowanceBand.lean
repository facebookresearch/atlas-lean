/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Envy-free room prices with nontransferable rent allowances -/

@[expose] public section
namespace MathlibExt.GameTheory.HousingAllowanceBand

/-- **A tenant's private rent difference between two rooms.** The tenant can apply
its own nontransferable allowance to either rent, but cannot keep unused credit.
The private outlay on each room is the positive part of its rent less the allowance.
Compare the first room with the second when their rents sum to the stated total.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares personal
and joint payoffs. The room-specific outlays under a personal allowance are specified here. -/
def gap (h R p : ℝ) := max 0 (p - h) - max 0 (R - p - h)

/-- **A rent allowance can support assignment to the lower valuer only over a bounded band.**
Both tenants prefer the first room before rent, by respective amounts $0<a<b$.
Assign it to the lower valuer, assign the second room to the higher valuer, and let
their nonnegative allowances be $H,h$. All rent pairs must be nonnegative and sum
to total $R$. Neither prefers to swap precisely for first-room rents between the
larger of $h+b,(R+b)/2$ and the smaller of $R,H+a$, endpoints included. Thus some
split works exactly when $h+b≤H+a$ and $h+b≤R≤2(H+a)-b$. For fixed $h,R$ with
$R≥h+b$, the least first tenant's allowance is the larger of $h+b$ and $(R+b)/2$,
less $a$. Below the rent band the rival cannot be deterred; above it the first tenant
cannot afford the premium. Equal private utilities suffice for acceptance.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns individual
participation. The support band for a fixed room assignment is derived here. -/
theorem band (a b h : ℝ) (values : 0 < a ∧ a < b) (allowance : 0 ≤ h) :
    let ok := fun H R p => 0≤p ∧ p≤R ∧ gap H R p≤a ∧ b≤gap h R p
    let lo := fun R => max (h + b) ((R + b) / 2)
    (∀ H≥0,∀ R p : ℝ, ok H R p ↔ lo R≤p ∧ p≤min R (H + a)) ∧
      (∀ H≥0,∀ R : ℝ, (∃ p, ok H R p) ↔ h + b≤H + a ∧ h + b≤R ∧ R≤2 * (H + a) - b) ∧
      ∀ R≥h + b, IsLeast {H : ℝ | 0≤H ∧ ∃ p, ok H R p} (lo R - a) := by
  intro ok lo; have bp := values.1.trans values.2
  have eff t R p (ord : R - p≤p) : gap t R p=min (2 * p - R) (max 0 (p - t)) := by
    dsimp [gap]; simp only [max_def, min_def]; split_ifs <;> linarith
  have loc H (nn : 0≤H) R p : ok H R p ↔ lo R≤p ∧ p≤min R (H + a) := by
    constructor
    · rintro ⟨_, cap, less, more⟩
      have order : R - p≤p := by
        by_contra no; have z := max_le_max_left (0 : ℝ) (show p - h≤R - p - h by linarith)
        dsimp [gap] at more; linarith only [more, bp, z]
      rw [eff _ _ _ order, le_min_iff] at more
      rw [eff _ _ _ order, min_le_iff] at less
      have cost : b≤p - h := by rcases le_max_iff.mp more.2 with x|x; exacts [by linarith, x]
      obtain r|r := less
      · linarith only [r, more.1, values.2]
      · exact ⟨max_le (by linarith only [cost]) (by linarith only [more.1]),
          le_min cap (by linarith only [(max_le_iff.mp r).2])⟩
    · rintro ⟨low, hi⟩; obtain ⟨l, r⟩ := max_le_iff.mp low; obtain ⟨cap, top⟩ := le_min_iff.mp hi
      have ord : R - p≤p := by linarith only [r, bp]
      refine ⟨by linarith only [allowance, bp, l], cap, ?_, ?_⟩
      · rw [eff _ _ _ ord]; apply min_le_iff.mpr; right
        exact max_le values.1.le (by linarith only [top])
      · rw [eff _ _ _ ord]
        exact le_min (by linarith only [r])
          ((show b≤p - h by linarith only [l]).trans (le_max_right ..))
  have totals H (nn : 0≤H) R : (∃ p, ok H R p) ↔ h + b≤H + a ∧ h + b≤R ∧ R≤2 * (H + a) - b := by
    constructor
    · rintro ⟨p, valid⟩; obtain ⟨l, u⟩ := (loc H nn R _).1 valid
      have low := max_le_iff.mp l; have hi := le_min_iff.mp u
      exact ⟨low.1.trans hi.2, low.1.trans hi.1, by linarith only [low.2, hi.2]⟩
    · rintro ⟨comp, loR, hiR⟩; refine ⟨lo R, (loc H nn R _).2 ⟨le_rfl, ?_⟩⟩
      apply le_min <;> apply max_le <;> linarith only [comp, loR, hiR, allowance]
  refine ⟨loc, totals, ?_⟩; intro R room
  have l := le_max_left (h + b) ((R + b) / 2); have r := le_max_right (h + b) ((R + b) / 2)
  have nn : 0≤lo R - a := by dsimp [lo]; linarith only [l, allowance, values.2]
  refine ⟨⟨nn, (totals _ nn R).2 ?_⟩, ?_⟩
  · dsimp [lo]; exact ⟨by linarith only [l], room, by linarith only [r]⟩
  · rintro H ⟨pos, p, valid⟩; obtain ⟨lower, upper⟩ := (loc H pos R p).1 valid
    linarith only [lower, (le_min_iff.mp upper).2]

end MathlibExt.GameTheory.HousingAllowanceBand
