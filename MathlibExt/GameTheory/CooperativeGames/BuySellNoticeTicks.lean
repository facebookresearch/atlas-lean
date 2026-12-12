/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # One more affordable tick in a reciprocal partnership sale -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BuySellNoticeTicks

/-- **Receipt on a binding buy-or-sell notice.** A proposer owns share $a$ with
$0<a<1$ and values the whole asset at $u$. A quote on tick $n$ prices the whole asset
at $nd$, with $d>0$. If the chooser buys, the proposer gets $a(nd)$; otherwise the
proposer pays $(1-a)nd$ and keeps the asset. The chooser buys at every affordable tick,
including its last one $k$, and sells at higher ones. This describes a public cash cap
when the chooser values the asset at least as highly as its largest affordable quote.
The proposer can fund a purchase and there are no transfers other than the purchase price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.1, pp. 284–285, asks about
bilateral trade. The reciprocal offer with an affordable tick cap is defined here. -/
def receipt (a d u : ℝ) (k n : ℕ) := if n ≤ k then a * (n * d) else u - (1 - a) * (n * d)

/-- **Another affordable quote can reduce the proposer's best receipt.** Under the
binding-cash rule, the optimum at cap $k$ is attained at the last buy tick $k$ or the
first forced-sale tick $k+1$. Both maximize exactly at the crossover. Increasing the
chooser's cap by one tick changes the optimized receipt by the number $(k+1)d-u$
clipped to $[-(1-a)d,ad]$. Thus its sign depends only on which side of the new quote
the proposer's whole-asset value lies, not on its ownership fraction. This compares
two public chooser budgets with the same tick size and a chooser willing to buy at
both caps; it does not minimize losses over arbitrary chooser responses.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.1, pp. 284–285, concerns trade
of an asset. The optimal notices and the one-tick liquidity effect are derived here. -/
theorem jump (a d u : ℝ) (share : a ∈ Set.Ioo 0 1) (tick : 0 < d) :
    let sale := fun k : ℕ => a * (k * d); let buy := fun k : ℕ => u - (1 - a) * ((k + 1) * d)
    let opt := fun k => max (sale k) (buy k)
    (∀ k, IsGreatest (Set.range (receipt a d u k)) (opt k) ∧
      ∀ n, receipt a d u k n=opt k ↔ (n=k ∧ buy k ≤ sale k) ∨ (n=k + 1 ∧ sale k ≤ buy k)) ∧
      ∀ k : ℕ, opt (k + 1) - opt k=max (-((1 - a) * d)) (min (a * d) (((k : ℝ) + 1) * d - u)) ∧
        (opt (k + 1) < opt k ↔ ((k : ℝ) + 1) * d < u) ∧
        (opt (k + 1)=opt k ↔ ((k : ℝ) + 1) * d=u) := by
  intro sale buy opt
  have pos := sub_pos.mpr share.2
  have stepS k : sale (k + 1)=sale k + a * d := by dsimp [sale]; push_cast; ring
  have stepB k : buy (k + 1)=buy k - (1 - a) * d := by dsimp [buy]; push_cast; ring
  have valS k n (h : n ≤ k) : receipt a d u k n=sale n := by simp [receipt, sale, h]
  have valB k n (h : k < n) : receipt a d u k n=u - (1 - a) * (n * d) := by simp [receipt, h.not_ge]
  have endB k : receipt a d u k (k + 1)=buy k := by
    rw [valB _ _ (by omega)]; dsimp [buy]; push_cast; ring
  constructor
  · intro k; have bounded n : receipt a d u k n ≤ opt k := by
      rcases le_or_gt n k with le|gt
      · rw [valS _ _ le]; apply le_trans _ (le_max_left ..); dsimp [sale]
        apply mul_le_mul_of_nonneg_left _ share.1.le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) tick.le
      · rw [valB _ _ gt]; apply le_trans _ (le_max_right ..); dsimp [buy]; apply sub_le_sub_left
        apply mul_le_mul_of_nonneg_left _ pos.le; apply mul_le_mul_of_nonneg_right _ tick.le
        exact_mod_cast gt
    refine ⟨⟨?_, fun _ ⟨n, h⟩ => h ▸ bounded n⟩, ?_⟩
    · rcases le_total (sale k) (buy k) with l|l
      · exact ⟨k + 1, (endB k).trans (max_eq_right l).symm⟩
      · exact ⟨k, (valS _ _ le_rfl).trans (max_eq_left l).symm⟩
    · intro n; constructor
      · intro hit; rcases le_or_gt n k with le|gt
        · rw [valS _ _ le] at hit; have low := le_max_left (sale k) (buy k)
          have high := le_max_right (sale k) (buy k); change _ ≤ opt k at low high
          have e : n=k := by
            by_contra ne; have l : (n : ℝ) < k := by exact_mod_cast lt_of_le_of_ne le ne
            have strict : sale n < sale k :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right l tick) share.1
            linarith only [strict, low, hit]
          subst n; exact Or.inl ⟨rfl, hit.symm ▸ high⟩
        · have e : n=k + 1 := by
            by_contra ne; have l : ((k : ℝ) + 1) < n := by exact_mod_cast (show k + 1 < n by omega)
            have high := le_max_right (sale k) (buy k); change _ ≤ opt k at high
            rw [valB _ _ gt] at hit; dsimp [buy] at high
            linarith only [hit, high, mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right l tick) pos]
          subst n; rw [endB] at hit; exact Or.inr ⟨rfl, hit.symm ▸ le_max_left ..⟩
      · rintro (⟨rfl, l⟩|⟨rfl, l⟩)
        · exact (valS _ _ le_rfl).trans (max_eq_left l).symm
        · exact (endB _).trans (max_eq_right l).symm
  · intro k; have v : sale k + a * d - buy k=((k : ℝ) + 1) * d - u := by dsimp [sale, buy]; ring
    have up := mul_pos share.1 tick; have down := mul_pos pos tick
    have diff : opt (k + 1) - opt k=max (-((1 - a) * d)) (min (a * d) (((k : ℝ) + 1) * d - u)) := by
      dsimp only [opt]; rw [stepS, stepB]; rcases le_total (buy k) (sale k) with l|l
      · rw [max_eq_left l, max_eq_left (by linarith), min_eq_left (by linarith only [l, v]),
          max_eq_right (by linarith)] ; ring
      · rw [max_eq_right l, min_eq_right (by linarith only [l, v])]
        rcases le_total (buy k - (1 - a) * d) (sale k + a * d) with hi|hi
        · rw [max_eq_left hi, max_eq_right (by linarith only [hi, v])]; linarith only [v]
        · rw [max_eq_right hi, max_eq_left (by linarith only [hi, v])]; ring
    refine ⟨diff, ?_, ?_⟩ <;> rcases le_total (a * d) (((k : ℝ) + 1) * d - u) with l|l <;>
      rcases le_total (-((1 - a) * d)) (((k : ℝ) + 1) * d - u) with z|z <;> grind

end MathlibExt.GameTheory.BuySellNoticeTicks
