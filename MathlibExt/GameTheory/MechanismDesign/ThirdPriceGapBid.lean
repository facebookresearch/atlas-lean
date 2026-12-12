/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Robust bidding in a three-bidder third-price auction -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ThirdPriceGapBid

/-- **Boundary regret of a third-price report.** The bidder's value is $v≥0$, report $b≥0$,
and the two nonnegative rival bids differ by at most $G≥0$. If this bidder receives the
item it pays the smaller rival bid. Ties with the larger rival bid may be settled either
way. Compared with choosing in hindsight whether to buy at that price, the worst regret is
the larger of the possible overpayment and the possible missed gain, each truncated at zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 14.1, p. 264, asks about failure of
truthfulness for third price. This bounded-gap regret benchmark is defined here. -/
def risk (v b G : ℝ) := max (max 0 (b - v)) (max 0 (v - max 0 (b - G)))

/-- **Exact worst loss for each bid.** Let $h,l$ be the larger and smaller rival reports.
At $b≥h$ a winning bidder's hindsight loss is $(l-v)_+$, whereas at $b≤h$ a losing
bidder's loss is $(v-l)_+$. When $0≤l≤h≤l+G$, the maximum is attained: the worst winning
case uses $h=l=b$, and the worst losing case uses $h=b$ and $l=\max(0,b-G)$. This includes
both outcomes at the boundary; it need not be an attained maximum under a fixed tie priority.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 14.1, p. 264, specifies the three-bidder
third-price rule. The exact worst regret and the two rival profiles are proved here. -/
theorem worst (v b G : ℝ) (hb : 0 ≤ b) (hG : 0 ≤ G) :
    IsGreatest {r : ℝ | ∃ l h : ℝ, 0 ≤ l ∧ l ≤ h ∧ h ≤ l + G ∧
      ((h ≤ b ∧ r=max 0 (l - v)) ∨ (b ≤ h ∧ r=max 0 (v - l)))} (risk v b G) := by
  let l := max 0 (b - G); have lo : 0 ≤ l := le_max_left ..
  have hi : l ≤ b := max_le hb (by linarith); have spread : b ≤ l + G := by
    linarith [show b - G ≤ l from le_max_right ..]
  constructor
  · rcases le_total (max 0 (b - v)) (max 0 (v - l)) with h | h
    · exact ⟨l, b, lo, hi, spread, Or.inr ⟨le_rfl, max_eq_right h⟩⟩
    · exact ⟨b, b, hb, le_rfl, by linarith, Or.inl ⟨le_rfl, max_eq_left h⟩⟩
  · rintro _ ⟨p, h, pn, ph, hg, (⟨win, rfl⟩|⟨lose, rfl⟩)⟩
    · exact (max_le_max_left _ (by linarith : p - v ≤ b - v)).trans (le_max_left ..)
    · have small : l ≤ p := max_le pn (by linarith)
      exact (max_le_max_left _ (by linarith : v - p ≤ v - l)).trans (le_max_right ..)

/-- **Minimax bid and all minimizers.** At fixed nonnegative $v,G$, the optimal worst
hindsight loss in the third-price model is $\min(v,G/2)$. When $v>G/2$, the unique minimax
bid is $v+G/2$. When $v≤G/2$, every bid from zero through $2v$ is minimax and no other
nonnegative bid is. In particular bidding one's value is not generally minimax either.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 14.1, p. 264, asks whether truthful bidding
is dominant. The distribution-free minimax result with a bound on rival spread is proved here. -/
theorem minimax (v G : ℝ) (hv : 0 ≤ v) (hG : 0 ≤ G) : let M := min v (G / 2)
    IsLeast ((fun b => risk v b G) '' Set.Ici (0 : ℝ)) M ∧
      ∀ b : ℝ, 0 ≤ b → (risk v b G=M ↔ if v ≤ G / 2 then b ≤ 2 * v else b=v + G / 2) := by
  intro M
  have lower (b : ℝ) : M ≤ risk v b G := by
    dsimp [M, risk]; simp only [min_def, max_def]; split_ifs <;> linarith
  refine ⟨⟨⟨v + M, by change 0 ≤ v + M; exact add_nonneg hv (le_min hv (by linarith)), ?_⟩, ?_⟩, ?_⟩
  · dsimp [risk, M]; simp only [min_def, max_def]; split_ifs <;> linarith
  · rintro _ ⟨b, _, rfl⟩; exact lower b
  · intro b _; dsimp [risk, M]; simp only [min_def, max_def]; split_ifs <;>
      constructor <;> intro h <;> linarith

end MathlibExt.GameTheory.ThirdPriceGapBid
