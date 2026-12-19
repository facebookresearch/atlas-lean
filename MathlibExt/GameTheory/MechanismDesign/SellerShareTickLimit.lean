/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # A tie discontinuity when bidders share a second-price seller's receipts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SellerShareTickLimit

/-- **Net payoffs when both bidders own half the sale receipts.** The first bidder
values the good at $l$, the second at $h$. Given bids $x,y$, the higher bid wins and pays
the other bid; equality favors the first bidder. Both receive half the payment, including
the winner. The losing bidder can therefore gain by increasing a still-losing bid.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 14.2, p. 264, asks about ordinary
two-bidder second-price bidding. The shared-receipt payoffs are defined here. -/
def payoff (l h x y : ℝ) : ℝ × ℝ :=
  if y ≤ x then (l - y / 2, y / 2) else (x / 2, h - x / 2)

/-- **Efficient pure equilibria on vanishing bid grids approach a nonequilibrium tie.**
Suppose $0≤l<p<h$. With all nonnegative real bids available, there is no pure Nash
equilibrium. But on every grid of nonnegative multiples of $g=p/(n+1)$, the bids
$(p,p+g)$ are an equilibrium, allocating to the higher-value bidder. For any positive
tolerance the gap can be made smaller than that tolerance while the lower bid stays
exactly $p$. At the limiting tie the lower-value bidder wins and the second bidder
strictly benefits from bidding above $p$. Both owners' deviations are tested against
the full relevant bid menu, not just against the two displayed bids.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 14.2, p. 264, concerns a bidder
without a seller stake. The grid equilibria and continuous nonexistence are proved here. -/
theorem bids (l h p : ℝ) (value : 0 ≤ l) (low : l < p) (high : p < h) :
    let eq := fun (S : Set ℝ) x y => x ∈ S ∧ y ∈ S ∧
      (∀ z ∈ S, (payoff l h z y).1 ≤ (payoff l h x y).1) ∧
      ∀ z ∈ S, (payoff l h x z).2 ≤ (payoff l h x y).2
    let grid := fun g : ℝ => {z : ℝ | ∃ i : ℕ, z=(i : ℝ) * g}
    let gap := fun n : ℕ => p / ((n : ℝ) + 1)
    (¬ ∃ x y, eq (Set.Ici 0) x y) ∧ (∀ n, eq (grid (gap n)) p (p + gap n)) ∧
      (∀ e>0,∃ n, 0<gap n ∧ gap n<e) ∧ (payoff l h p p).2 < (payoff l h p (p + 1)).2 := by
  intro eq grid gap
  have pp := value.trans_lt low
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, hx, hy, one, two⟩; change 0 ≤ x at hx; change 0 ≤ y at hy
    rcases lt_trichotomy x y with left|tie|right
    · have z := one ((x + y) / 2) (show 0 ≤ (x + y) / 2 by linarith)
      simp [payoff, not_le.mpr left, show ¬y ≤ (x + y) / 2 by linarith] at z; linarith
    · subst y; by_cases below : x<h
      · have z := two (x + 1) (show 0 ≤ x + 1 by linarith); norm_num [payoff] at z; linarith
      · have lx : l<x := by linarith
        have z := one ((l + x) / 2) (show 0 ≤ (l + x) / 2 by linarith)
        simp [payoff, show ¬x ≤ (l + x) / 2 by linarith] at z; linarith
    · have z := two ((x + y) / 2) (show 0 ≤ (x + y) / 2 by linarith)
      simp [payoff, right.le, show (x + y) / 2 ≤ x by linarith] at z; linarith
  · intro n; have den : 0 < (n : ℝ) + 1 := by positivity
    have g : 0<gap n := div_pos pp den
    have unit : ((n : ℝ) + 1) * gap n=p := by dsimp [gap]; field_simp
    have jump : p<p + gap n := by linarith
    refine ⟨⟨n + 1, by push_cast; linarith only [unit]⟩,
      ⟨n + 2, by push_cast; linarith only [unit]⟩, ?_, ?_⟩
    · rintro z ⟨i, rfl⟩; by_cases wins : p + gap n ≤ (i : ℝ) * gap n
      · simp [payoff, wins, not_le.mpr jump]; linarith
      · have bound : i ≤ n + 1 := by
          by_contra! bigger; have le : n + 2 ≤ i := by omega
          have cast : (n : ℝ) + 2 ≤ i := by exact_mod_cast le
          linarith only [wins, mul_le_mul_of_nonneg_right cast g.le, unit]
        have cast : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast bound
        simp [payoff, wins, not_le.mpr jump]
        linarith only [unit, mul_le_mul_of_nonneg_right cast g.le]
    · intro z _; by_cases le : z ≤ p <;> simp [payoff, le, not_le.mpr jump]; linarith
  · intro e ep; obtain ⟨n, hn⟩ := exists_nat_gt (p / e); have den : 0 < (n : ℝ) + 1 := by positivity
    refine ⟨n, div_pos pp den, (div_lt_iff₀ den).2 ?_⟩; linarith only [(div_lt_iff₀ ep).1 hn, ep]
  · norm_num [payoff]; linarith

end MathlibExt.GameTheory.SellerShareTickLimit
