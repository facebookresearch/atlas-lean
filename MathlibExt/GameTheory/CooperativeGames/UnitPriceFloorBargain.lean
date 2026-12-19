/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # A unit-price floor in a bilateral quantity bargain -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UnitPriceFloorBargain

/-- **Gains from a quantity bargain with a unit selling price.** A seller supplies
quantity $q$ at zero cost and receives $qp$. The buyer's gross value is $q(1-q)$,
so the residual at unit price $p$ is $q(1-q-p)$. The fallback for each is zero.
Only nonnegative quantities and prices with $q+p≤1$ are considered.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, optimizes the
product of the two gains over disagreement. The demand and transfers are defined here. -/
def gains (q p : ℝ) : ℝ × ℝ := (q * p, q * (1 - q - p))

/-- **A unit price floor can leave the seller worse off than bargaining without it.**
Let the minimum price $f$ lie in $[0,1)$. Over all admissible price and quantity
agreements with price at least $f$, the unique Nash-product maximizer charges
$P=\max(f,1/4)$ and supplies $2(1-P)/3$. With no minimum the seller earns $1/8$.
A floor improves this payoff strictly exactly between $1/4$ and $3/4$; beyond
$3/4$ the seller strictly loses, even though the negotiated unit price rises.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, uses a product
of gains above fallback. The price restriction and seller-payoff reversal are derived here. -/
theorem floor (f : ℝ) (range : f ∈ Set.Ico 0 1) :
    let P := max f (1 / 4); let Q := 2 * (1 - P) / 3
    let score := fun q p => (gains q p).1 * (gains q p).2
    let ok := fun q p : ℝ => 0≤q ∧ f≤p ∧ q + p≤1
    ok Q P ∧ (∀ q p, ok q p → score q p≤score Q P ∧ (score q p=score Q P ↔ q=Q ∧ p=P)) ∧
      (1 / 8<(gains Q P).1 ↔ 1 / 4<f ∧ f<3 / 4) ∧ ((gains Q P).1<1 / 8 ↔ 3 / 4<f) := by
  intro P Q score ok
  have pf : f≤P := le_max_left ..; have pl : 1 / 4≤P := le_max_right ..
  have ph : P<1 := max_lt range.2 (by norm_num)
  let F := fun x : ℝ => x * (1 - x) ^ 3
  have derivF x : deriv F x=(1 - x) ^ 2 * (1 - 4 * x) := by
    have h := (hasDerivAt_id x).mul (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 3)
    change deriv (id * ((fun _ : ℝ => (1 : ℝ)) - id) ^ 3) x=_
    rw [h.deriv]; dsimp; ring
  have inc : StrictMonoOn F (Set.Icc 0 (1 / 4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by dsimp [F]; fun_prop)
    intro x hx; rw [interior_Icc] at hx; rw [derivF]
    exact mul_pos (sq_pos_of_pos (by linarith [hx.2])) (by linarith [hx.2])
  have dec : StrictAntiOn F (Set.Icc (1 / 4) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (by dsimp [F]; fun_prop)
    intro x hx; rw [interior_Icc] at hx; rw [derivF]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith [hx.2])) (by linarith [hx.1])
  have peak p (lo : f≤p) (hi : p≤1) (ne : p≠P) : F p<F P := by
    by_cases quarter : p<1 / 4
    · have bound : f≤1 / 4 := lo.trans quarter.le; dsimp [P]; rw [max_eq_right bound]
      exact inc ⟨range.1.trans lo, quarter.le⟩ ⟨by norm_num, le_rfl⟩ quarter
    · have ge := le_of_not_gt quarter; have next : P<p := lt_of_le_of_ne (max_le lo ge) ne.symm
      exact dec ⟨pl, ph.le⟩ ⟨ge, hi⟩ next
  have best : score Q P=4 * F P / 27 := by dsimp [score, Q, gains, F]; ring
  refine ⟨⟨by dsimp [Q]; linarith, pf, by dsimp [Q]; linarith⟩, ?_, ?_, ?_⟩
  · intro q p ⟨qn, fl, cap⟩; have pn := range.1.trans fl; have hi : p≤1 := by linarith
    have rem : 4 * F p / 27 - score q p=p * (q - 2 * (1 - p) / 3) ^ 2 * (q + (1 - p) / 3) := by
      dsimp [F, score, gains]; ring
    have low : score q p≤4 * F p / 27 := by
      nlinarith only [rem, mul_nonneg (mul_nonneg pn (sq_nonneg (q - 2 * (1 - p) / 3)))
        (show 0≤q + (1 - p) / 3 by linarith)]
    by_cases same : p=P
    · subst p; rw [best]; refine ⟨low, ?_, ?_⟩
      · intro eq; refine ⟨?_, rfl⟩; by_contra ne
        have pos : 0<(q - 2 * (1 - P) / 3) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
        nlinarith only [rem, eq, mul_pos (mul_pos (show 0<P by linarith) pos)
          (show 0<q + (1 - P) / 3 by linarith)]
      · rintro ⟨rfl, _⟩; exact best
    · have strict : score q p<score Q P := by rw [best]; linarith only [low, peak p fl hi same]
      exact ⟨strict.le, iff_of_false strict.ne (fun e => same e.2)⟩
  · dsimp [gains, Q]; by_cases h : f≤1 / 4
    · dsimp [P]; rw [max_eq_right h]; norm_num; grind
    · dsimp [P]; rw [max_eq_left (le_of_not_ge h)]; have l : 0<f - 1 / 4 := by linarith
      constructor
      · intro win; refine ⟨by linarith, ?_⟩; by_contra! no
        nlinarith only [win, mul_nonneg l.le (sub_nonneg.mpr no)]
      · rintro ⟨_, u⟩; nlinarith only [mul_pos l (sub_pos.mpr u)]
  · dsimp [gains, Q]; by_cases h : f≤1 / 4
    · dsimp [P]; rw [max_eq_right h]; norm_num; grind
    · dsimp [P]; rw [max_eq_left (le_of_not_ge h)]; have l : 0<f - 1 / 4 := by linarith
      constructor
      · intro lose; by_contra! no; nlinarith only [lose, mul_nonneg l.le (sub_nonneg.mpr no)]
      · intro u; nlinarith only [mul_pos l (sub_pos.mpr u)]

end MathlibExt.GameTheory.UnitPriceFloorBargain
