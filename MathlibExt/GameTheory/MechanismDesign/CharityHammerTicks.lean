/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Charity benefits and fine bid ticks -/

@[expose] public section
namespace MathlibExt.GameTheory.CharityHammerTicks

/-- **Twice a bidder's expected payoff including a public charity benefit.**
The high bidder takes the item for the lower bid. Both agents value the resulting
charity payment at half its face value. Equal bids give each a half chance of the
item, and the price is the common bid. With own value $v$, own bid $x$, and other
bid $y$, multiplying utility by two makes the three possible payments integral
when values and bids are in whole ticks. Bids cannot be negative and have no ceiling.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, tests deviations.
The public benefit and the fair tie convention are specified here. -/
def credit {R : Type*} [LinearOrder R] [Add R] [Sub R] (v x y : R) :=
  if y<x then v + v - y else if x<y then x else v

/-- **Every fine bid grid supports a band of charity prices but continuous bidding supports none.**
Value the item at two dollars for the first bidder and one for the second. With
$k≥2$ ticks per dollar and any nonnegative whole-tick bids, the full pure equilibrium
set has the lower-valued agent bidding any integer $p$ from $k$ through $2k$ and
the higher bidder posting exactly $p+1$. Hence all $k+1$ prices from one to two
dollars in steps of $1/k$ occur. With the same fair ties and all nonnegative real
bids allowed, there is no pure equilibrium, even though the bid gap on the finite
resolution grids is just one tick. There is no assumption of a bid-at-value ceiling.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
choices. The contrast between the two charity-auction bid domains is derived here. -/
theorem auctions :
    (∀ k : ℤ, 2≤k → ∀ x y : ℤ, 0≤x → 0≤y →
      (((∀ z≥0, credit (2 * k) z y≤credit (2 * k) x y) ∧
        (∀ z≥0, credit k z x≤credit k y x)) ↔ x=y + 1 ∧ k≤y ∧ y≤2 * k)) ∧
      ¬∃ x y : ℝ, 0≤x ∧ 0≤y ∧ (∀ z≥0, credit 2 z y≤credit 2 x y) ∧
        ∀ z≥0, credit 1 z x≤credit 1 y x := by
  constructor
  · intro k hk x y nx ny; constructor
    · rintro ⟨a, b⟩; rcases lt_trichotomy x y with less|same|more
      · have gain := a (x + 1) (by omega)
        have tight : y=x + 1 := by
          by_contra no; simp only [credit, not_lt.mpr less.le, less, show x + 1<y by omega,
            show ¬y<x + 1 by omega,↓reduceIte] at gain; omega
        have tie := a y ny; have lower := b x nx
        simp only [credit, lt_irrefl, less, not_lt.mpr less.le,↓reduceIte] at tie lower; omega
      · subst y; have raise := a (x + 1) (by omega)
        simp only [credit, show x<x + 1 by omega, lt_irrefl,↓reduceIte] at raise
        have drop := b (x - 1) (by omega)
        simp only [credit, show ¬x<x - 1 by omega, show x - 1<x by omega,
          lt_irrefl,↓reduceIte] at drop
        omega
      · have gain := b (y + 1) (by omega)
        have tight : x=y + 1 := by
          by_contra no; simp only [credit, not_lt.mpr more.le, more, show y + 1<x by omega,
            show ¬x<y + 1 by omega,↓reduceIte] at gain; omega
        have left := b x nx; have right := a y ny
        simp only [credit, lt_irrefl, more, not_lt.mpr more.le,↓reduceIte] at left right; omega
    · rintro ⟨rfl, lo, hi⟩; constructor <;> intro z _ <;> dsimp [credit] <;> split_ifs <;> omega
  · rintro ⟨x, y, nx, ny, a, b⟩; rcases lt_trichotomy x y with less|same|more
    · have e := a ((x + y) / 2) (by linarith)
      simp only [credit, less, not_lt.mpr less.le, show ¬y<(x + y) / 2 by linarith,
        show (x + y) / 2<y by linarith,↓reduceIte] at e; linarith
    · subst y; have up := a (x + 1) (by linarith)
      simp only [credit, show x<x + 1 by linarith, lt_irrefl,↓reduceIte] at up
      have down := b (x - 1 / 2) (by linarith)
      simp only [credit, show ¬x<x - 1 / 2 by linarith, show x - 1 / 2<x by linarith, lt_irrefl,
        ↓reduceIte] at down; linarith
    · have e := b ((x + y) / 2) (by linarith)
      simp only [credit, more, not_lt.mpr more.le, show ¬x<(x + y) / 2 by linarith,
        show (x + y) / 2<x by linarith,↓reduceIte] at e; linarith

end MathlibExt.GameTheory.CharityHammerTicks
