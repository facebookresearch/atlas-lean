/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Locating a platform's own ad in a ranked slot menu -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.HouseSlotPlacement
open Finset

/-- **Net value of reserving one of $n+1$ positions for the platform.** Click rates
are $c_j$ in descending order. Start from the ranked auction's revenue in click-level
form: each remaining position's rate is multiplied by its rank coefficient $w_j$.
For decreasing values $b_j$ the usual externality coefficients (numbering from zero)
are $(j+1)b_{j+1}-j b_j$. The remaining $n$ positions retain their relative order.
The platform values its own clicks at $t$ each. It buys no place in its own auction.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.5, p. 286, considers ranked
advertising payments. The reserved position and house-click term are defined here. -/
def total (n : ℕ) (c w : ℕ → ℝ) (t : ℝ) (k : ℕ) :=
  c k * t+∑ j ∈ range n, (if j<k then c j else c (j + 1)) * w j

/-- **A specified position is optimal exactly between two families of click values.**
For $n+1$ strictly decreasing click rates and fixed revenue coefficients, consider any
reserved rank $k≤n$. For a lower position $j>k$, the required minimum house-click value
is the click-drop-weighted average of the intervening revenue coefficients. For a higher
position $i<k$, the same type of average is an upper bound. All those inequalities are
needed, not just the adjacent comparisons; a rank for which a lower bound exceeds an
upper bound is never optimal. The comparison includes equality, permitting multiple
positions to maximize net value at the same price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.5, p. 286, asks about slot
allocation and charges. The house-position comparisons are derived here. -/
theorem place (n : ℕ) (c w : ℕ → ℝ) (fall : ∀ i j, i < j → j ≤ n → c j < c i) (k : ℕ)
    (valid : k ≤ n) :
    let fee := fun i j => (∑ a ∈ Ico i j, (c a - c (a + 1)) * w a) / (c i - c j)
    let best := fun t => ∀ j ≤ n, total n c w t j ≤ total n c w t k
    (∀ i j, i < j → j ≤ n → ∀ t, total n c w t i - total n c w t j=(c i - c j) * (t - fee i j)) ∧
      (∀ t, best t ↔ (∀ j, k < j → j ≤ n → fee k j ≤ t) ∧ (∀ i < k, t ≤ fee i k)) ∧
      (∀ i j, i < k → k < j → j ≤ n → fee i k < fee k j → ∀ t,¬best t) := by
  classical
  intro fee best
  let cash := fun k => ∑ j ∈ range n, (if j<k then c j else c (j + 1)) * w j
  have step i (bound : i < n) : cash (i + 1) - cash i=(c i - c (i + 1)) * w i := by
    dsimp [cash]; rw [← sum_sub_distrib]
    calc _ = ∑ j ∈ range n, (if j=i then (c i - c (i + 1)) * w i else 0) := by
              apply sum_congr rfl; intro j _; rcases lt_trichotomy j i with l|e|r
              · simp [l, show j < i + 1 from by omega, l.ne]
              · subst j; simp; ring
              · simp [show ¬ j < i + 1 from by omega, show ¬ j < i from by omega, r.ne']
         _ = _ := by simp [bound]
  have steps i j (le : i ≤ j) (jn : j ≤ n) :
      cash j - cash i=∑ a ∈ Ico i j, (c a - c (a + 1)) * w a := by
    induction j with
    | zero => have e : i=0 := by omega
              simp [e]
    | succ j ih => rcases lt_or_eq_of_le le with lt|eq
                   · have ij : i ≤ j := by omega
                     rw [sum_Ico_succ_top ij,← ih ij (by omega)]
                     linarith only [step j (by omega)]
                   · rw [eq]; simp
  have diff i j (ij : i < j) (jn : j ≤ n) t :
      total n c w t i - total n c w t j=(c i - c j) * (t - fee i j) := by
    have d := sub_pos.mpr (fall i j ij jn)
    have e : fee i j * (c i - c j)=cash j - cash i :=
      (div_mul_cancel₀ _ d.ne').trans (steps i j ij.le jn).symm
    change c i * t + cash i - (c j * t + cash j)=_; linarith only [e]
  have chart t : best t ↔ (∀ j, k < j → j ≤ n → fee k j ≤ t) ∧ (∀ i < k, t ≤ fee i k) := by
    constructor
    · intro yes; constructor
      · intro j kj jn; by_contra! less
        have neg := mul_neg_of_pos_of_neg (sub_pos.mpr (fall k j kj jn)) (sub_neg.mpr less)
        linarith only [diff k j kj jn t, neg, yes j jn]
      · intro i ik; by_contra! more
        have pos := mul_pos (sub_pos.mpr (fall i k ik valid)) (sub_pos.mpr more)
        linarith only [diff i k ik valid t, pos, yes i (ik.le.trans valid)]
    · rintro ⟨lo, hi⟩ j jn; rcases lt_trichotomy j k with l|eq|r
      · have neg := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (fall j k l valid)).le
            (sub_nonpos.mpr (hi _ l))
        linarith only [diff j k l valid t, neg]
      · rw [eq]
      · have pos := mul_nonneg (sub_pos.mpr (fall k j r jn)).le (sub_nonneg.mpr (lo _ r jn))
        linarith only [diff k j r jn t, pos]
  refine ⟨diff, chart, ?_⟩; intro i j ik kj jn cross t yes; obtain ⟨lo, hi⟩ := (chart t).1 yes
  exact cross.not_ge ((lo j kj jn).trans (hi i ik))

end MathlibExt.GameTheory.HouseSlotPlacement
