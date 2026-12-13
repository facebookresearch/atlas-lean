/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # How a divisible bargaining pot changes the choice of physical settlement -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CashBargainPhysicalOrder

/-- **Best gain product for one physical settlement followed by a cash division.**
The physical gains are nonnegative, their sum is $s$, and their absolute difference
is $d$. A further pot $t≥0$ adds one unit of utility per unit assigned to either
party. After using cash to narrow the gap as far as possible, remaining disparity
is $\max(0,d-t)$. The expression is the product of the two resulting gains.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, gives the product
criterion. The cash division and discrete physical alternatives are specified here. -/
def score (s d t : ℝ) := ((s + t) ^ 2 - (max 0 (d - t)) ^ 2) / 4

/-- **The total physical gain of a chosen bargain cannot fall when more cash is added.**
Consider any menu of physical settlements with nonnegative utility gains to two
parties. For each nonnegative cash budget choose a settlement maximizing the gain
product under its best cash split. Between two strictly increasing budgets any
choices of maximizers, even at ties, have weakly increasing physical gain sums.
More precisely, if a larger-total settlement weakly beats a smaller-total one at
the first budget, it strictly beats it at the second. Two alternatives already
suffice for a strict change: physical gains $(4,0)$ and $(1,2)$ tie at one unit
of cash, with the smaller-total choice better at zero and worse at two.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, optimizes the
product of gains. The comparison across physical menus and cash budgets is derived here. -/
theorem choice {I : Type*} (a b : I → ℝ) (nn : ∀ i, 0 ≤ a i ∧ 0 ≤ b i)
    (t u : ℝ) (nt : 0 ≤ t) (rise : t < u) :
    let s := fun i => a i + b i; let d := fun i => |a i - b i|
    let W := fun i c => score (s i) (d i) c
    (∀ i j, s j<s i → W j t≤W i t → W j u<W i u) ∧
      (∀ i j, (∀ k, W k t≤W i t) → (∀ k, W k u≤W j u) → s i≤s j) ∧
      score 4 4 0<score 3 1 0 ∧ score 4 4 1=score 3 1 1 ∧ score 3 1 2<score 4 4 2 := by
  intro s d W
  have sc i j (total : s j<s i) (wins : W j t≤W i t) : W j u<W i u := by
    have sj : 0≤s j := add_nonneg (nn j).1 (nn j).2
    let A := fun x => max 0 (d i - x); let B := fun x => max 0 (d j - x)
    have zeroA x : 0≤A x := le_max_left ..
    have zeroB x : 0≤B x := le_max_left ..
    change ((s j + t) ^ 2 - (B t) ^ 2) / 4≤((s i + t) ^ 2 - (A t) ^ 2) / 4 at wins
    change ((s j + u) ^ 2 - (B u) ^ 2) / 4<((s i + u) ^ 2 - (A u) ^ 2) / 4
    rcases le_total (d i) (d j) with easier|harder
    · have le : A u≤B u := max_le_max_left _ (sub_le_sub_right easier _)
      have base := mul_pos (sub_pos.mpr total) (show 0<s i + s j + 2 * u by linarith)
      nlinarith only [base, mul_self_le_mul_self (zeroA _) le]
    · have order x : B x≤A x := max_le_max_left _ (sub_le_sub_right harder x)
      have lower : A u - B u≤A t - B t := by
        simp only [A, B, max_def]; split_ifs <;> linarith
      have upper : A u + B u≤A t + B t := add_le_add
        (max_le_max_left _ (sub_le_sub_left rise.le _))
        (max_le_max_left _ (sub_le_sub_left rise.le _))
      have gap := mul_le_mul lower upper (add_nonneg (zeroA u) (zeroB u)) (sub_nonneg.mpr (order t))
      nlinarith only [gap, wins, mul_pos (sub_pos.mpr total) (sub_pos.mpr rise)]
  refine ⟨sc, ?_, by norm_num [score], by norm_num [score], by norm_num [score]⟩
  intro i j first last; by_contra! rev; exact (sc i j rev (first j)).not_ge (last i)

end MathlibExt.GameTheory.CashBargainPhysicalOrder
