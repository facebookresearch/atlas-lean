/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Joint posted-price choice with retroactive refund protection -/

@[expose] public section
namespace MathlibExt.GameTheory.JointRefundPriceLock

/-- **Two-period revenue under a markdown guarantee.** All early buyers at price $x$
are entitled to fraction $r$ of any subsequent reduction to $y$. Independent cohorts
have quantities $3-x$ and $2-y$. The seller jointly posts both prices in $[0,2]$;
there is no strategic waiting, and a price increase generates no payment from early buyers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
payoff comparison. The intertemporal guarantee and the two demands are specified here. -/
def receipts (r x y : ℝ) := x * (3 - x) + y * (2 - y) - r * (3 - x) * max 0 (x - y)

/-- **A partial refund can lock both optimal prices at the same level.** For
reimbursement below two sevenths the unique revenue-maximizing pair has a strictly
higher first price. At and above two sevenths the seller optimally posts five quarters
both times and pays no refunds. Neither the first price nor the mass of protected
buyers is held fixed. The maximization includes price increases as well as markdowns.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares all feasible
choices. The threshold for jointly choosing both prices under a refund is proved here. -/
theorem lock (r : ℝ) (share : r ∈ Set.Icc 0 1) :
    let I := Set.Icc (0 : ℝ) 2
    let X := fun t : ℝ => (6 - 8 * t - 3 * t ^ 2) / (4 - 4 * t - t ^ 2)
    let Y := fun t : ℝ => (4 - t - 3 * t ^ 2) / (4 - 4 * t - t ^ 2)
    let c : ℝ := 2 / 7
    (∀ x y, (x ∈ I ∧ y ∈ I ∧ ∀ u ∈ I,∀ v ∈ I, receipts r u v≤receipts r x y) ↔
      (r<c ∧ x=X r ∧ y=Y r) ∨ (c≤r ∧ x=5 / 4 ∧ y=5 / 4)) ∧ (r<c → Y r<X r) := by
  intro I X Y c
  let bare := fun t x y : ℝ => x * (3 - x) + y * (2 - y) - t * (3 - x) * (x - y)
  have cap t (nn : 0≤t) x (hx : x ∈ I) y : receipts t x y≤bare t x y := by
    dsimp [receipts, bare]; have w := mul_nonneg nn (show 0≤3 - x by linarith only [hx.2])
    linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) w]
  have low t (nn : 0≤t) (small : t≤c) :
      X t ∈ I ∧ Y t ∈ I ∧ Y t≤X t ∧ (t<c → Y t<X t) ∧
        ∀ u ∈ I,∀ v ∈ I, receipts t u v≤receipts t (X t) (Y t) ∧
          (receipts t u v=receipts t (X t) (Y t) → u=X t ∧ v=Y t) := by
    dsimp [c] at small; have sq := mul_nonneg nn (show 0≤2 / 7 - t by linarith)
    let D := 4 - 4 * t - t ^ 2; have pd : 0<D := by dsimp [D]; nlinarith only [small, sq, nn]
    have xD : X t * D=6 - 8 * t - 3 * t ^ 2 := div_mul_cancel₀ _ pd.ne'
    have yD : Y t * D=4 - t - 3 * t ^ 2 := div_mul_cancel₀ _ pd.ne'
    have gap : Y t≤X t := by apply (div_le_div_iff_of_pos_right pd).2; linarith only [small]
    refine ⟨⟨div_nonneg (by nlinarith only [sq, small, nn]) pd.le, (div_le_iff₀ pd).2 ?_⟩,
      ⟨div_nonneg (by nlinarith only [sq, small, nn]) pd.le, (div_le_iff₀ pd).2 ?_⟩, gap, ?_, ?_⟩
    · dsimp [D]; nlinarith only [sq_nonneg t]
    · dsimp [D]; nlinarith only [small, sq_nonneg t]
    · intro lt; apply (div_lt_div_iff_of_pos_right pd).2; dsimp [c] at lt; linarith only [lt]
    · intro u hu v _; have a : (2 - 2 * t) * X t + t * Y t=3 - 3 * t := by
        apply (mul_right_cancel₀ pd.ne'); calc
          _ = (2 - 2 * t) * (X t * D) + t * (Y t * D) := by ring
          _ = _ := by rw [xD, yD]; dsimp [D]; ring
      have b : t * X t + 2 * Y t=2 + 3 * t := by
        apply (mul_right_cancel₀ pd.ne'); calc
          _ = t * (X t * D) + 2 * (Y t * D) := by ring
          _ = _ := by rw [xD, yD]; dsimp [D]; ring
      let e := u - X t; let f := v - Y t + t * e / 2
      have diff : bare t (X t) (Y t) - bare t u v=D * e ^ 2 / 4 + f ^ 2 := by
        dsimp [bare, D, e, f]; linear_combination (u - X t) * a + (v - Y t) * b
      have exactTop : receipts t (X t) (Y t)=bare t (X t) (Y t) := by
        dsimp [receipts, bare]; rw [max_eq_right (sub_nonneg.mpr gap)]
      have bound := cap t nn u hu v; rw [exactTop]
      have pp := mul_nonneg pd.le (sq_nonneg e); have qq := sq_nonneg f
      refine ⟨by linarith only [bound, diff, pp, qq], ?_⟩; intro eq
      have ez : e=0 := by
        by_contra ne; nlinarith only [bound, eq, diff, qq, mul_pos pd (sq_pos_of_ne_zero ne)]
      have fz : f=0 := by by_contra ne; nlinarith only [bound, eq, diff, pp, sq_pos_of_ne_zero ne]
      exact ⟨sub_eq_zero.mp ez, by dsimp [f] at fz; rw [ez] at fz; linarith only [fz]⟩
  have mid : X c=5 / 4 ∧ Y c=5 / 4 := by norm_num [X, Y, c]
  have result t (h : 0≤t) (s : t≤c) := low t h s
  constructor
  · intro x y; by_cases l : r<c
    · have z := result r share.1 l.le
      simp only [l, not_le.mpr l, true_and, false_and, or_false]
      constructor
      · rintro ⟨hx, hy, win⟩; have v := z.2.2.2.2 x hx y hy
        exact v.2 (le_antisymm v.1 (win _ z.1 _ z.2.1))
      · rintro ⟨rfl, rfl⟩; exact ⟨z.1, z.2.1, fun u hu v hv => (z.2.2.2.2 u hu v hv).1⟩
    · have above := le_of_not_gt l; have z := result c (by dsimp [c]; norm_num) le_rfl
      rw [mid.1, mid.2] at z; simp only [l, above, true_and, false_and, false_or]
      have same : receipts r (5 / 4) (5 / 4)=receipts c (5 / 4) (5 / 4) := by simp [receipts]
      have mon u (hu : u ∈ I) v : receipts r u v≤receipts c u v := by
        dsimp [receipts]; have a := mul_le_mul_of_nonneg_right above
            (show 0≤3 - u by linarith only [hu.2])
        linarith only [mul_le_mul_of_nonneg_right a (le_max_left 0 (u - v))]
      constructor
      · rintro ⟨hx, hy, win⟩; have hi := win _ z.1 _ z.2.1; rw [same] at hi
        have v := z.2.2.2.2 x hx y hy; exact v.2 (le_antisymm v.1 (hi.trans (mon x hx y)))
      · rintro ⟨rfl, rfl⟩; refine ⟨z.1, z.2.1, ?_⟩; intro u hu v hv
        exact (mon u hu v).trans ((z.2.2.2.2 u hu v hv).1.trans_eq same.symm)
  · intro lt; exact (low r share.1 lt.le).2.2.2.1 lt

end MathlibExt.GameTheory.JointRefundPriceLock
