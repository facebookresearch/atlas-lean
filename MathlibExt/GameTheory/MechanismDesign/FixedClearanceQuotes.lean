/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Named prices under uncertainty about which buyer arrives first -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FixedClearanceQuotes

/-- **Receipts from two named quotes in fair random arrival order.** One item is
reserved for the first willing visitor. Two visitors have independent uniform
values on the unit interval and independent, equiprobable arrival orders. A quote
is attached to the visitor rather than their position in the line. Prices $x,y$
in the closed unit interval give a no-sale probability of $xy$ in either order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes
randomized choices. The independent ordering and the sale rule are specified here. -/
def receipts (x y : ℝ) :=
  (x * (1 - x) + x * y * (1 - y) + y * (1 - y) + y * x * (1 - x)) / 2

/-- **Identical buyers in random order can warrant different prices.** Fix the sale
probability to $1-t²$ with $0<t<1$. Put $S=\max(2t,(1-t²)/2)$. The optimal quotes
are the two roots of $z²-Sz+t²=0$, assigned in either order. These are feasible and
they give every maximum over price pairs with the required sale frequency. The
unique symmetric optimum charges $t$ to each visitor when $1-t²≤4t$. When this
inequality fails, the roots are different and the common quote is strictly worse
than either assignment of the two optimal prices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the mixed
choice setting. The optimal dispersion of named prices under equal priority is derived here. -/
theorem dispersion (t : ℝ) (target : t ∈ Set.Ioo 0 1) :
    let S := max (2 * t) ((1 - t ^ 2) / 2); let D := Real.sqrt (S ^ 2 - 4 * t ^ 2)
    let L := (S - D) / 2; let H := (S + D) / 2
    let ok := fun x y : ℝ => x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧ x * y=t ^ 2
    ok L H ∧ ok H L ∧ (L=H ↔ 1 - t ^ 2≤4 * t) ∧
      (∀ x y, ok x y → receipts x y≤receipts L H ∧
        (receipts x y=receipts L H ↔ (x=L ∧ y=H) ∨ (x=H ∧ y=L))) ∧
      (receipts t t<receipts L H ↔ 4 * t<1 - t ^ 2) := by
  intro S D L H ok; have tp := target.1; have tu := target.2
  have lower : 2 * t≤S := le_max_left ..
  have upper : S≤1 + t ^ 2 := by
    apply max_le <;> nlinarith only [sq_nonneg (1 - t), sq_nonneg t]
  have ts : t ^ 2<1 := by nlinarith only [mul_pos (sub_pos.mpr tu) (show 0<1 + t by linarith)]
  have rad : 0≤S ^ 2 - 4 * t ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lower) (show 0≤S + 2 * t by linarith)]
  have root : D ^ 2=S ^ 2 - 4 * t ^ 2 := Real.sq_sqrt rad; have dn : 0≤D := Real.sqrt_nonneg _
  have d1 : D≤S := by
    by_contra! no
    nlinarith only [root, sq_nonneg t, mul_pos (sub_pos.mpr no) (show 0<D + S by linarith)]
  have d2 : D≤2 - S := by
    by_contra! no
    nlinarith only [root, upper, mul_pos (sub_pos.mpr no) (show 0<D + (2 - S) by linarith)]
  have sum : L + H=S := by dsimp [L, H]; ring
  have pair : L * H=t ^ 2 := by dsimp [L, H]; nlinarith only [root]
  have lrange : L ∈ Set.Icc (0 : ℝ) 1 := by dsimp [L]; constructor <;> linarith
  have hrange : H ∈ Set.Icc (0 : ℝ) 1 := by dsimp [H]; constructor <;> linarith
  have coinc : L=H ↔ 1 - t ^ 2≤4 * t := by
    constructor
    · intro same; have zero : D=0 := by dsimp [L, H] at same; linarith only [same]
      have eq : S=2 * t := by
        apply le_antisymm _ lower; by_contra! no; rw [zero] at root
        nlinarith only [root, mul_pos (sub_pos.mpr no) (show 0<S + 2 * t by linarith)]
      have bound : (1 - t ^ 2) / 2≤S := le_max_right ..; linarith
    · intro high; have eq : S=2 * t := max_eq_left (by linarith); rw [eq] at root
      have zero : D=0 := by nlinarith only [root, sq_nonneg D]
      dsimp [L, H]; rw [zero]; ring
  have model x y (prod : x * y=t ^ 2) : receipts x y=
      2 * t ^ 2 + (1 - t ^ 2) * (x + y) / 2 - (x + y) ^ 2 / 2 := by
    dsimp [receipts]; rw [← prod]; ring
  have win x y (legal : ok x y) : receipts x y≤receipts L H ∧
      (receipts x y=receipts L H ↔ (x=L ∧ y=H) ∨ (x=H ∧ y=L)) := by
    obtain ⟨a, b, p⟩ := legal
    have above : 2 * t≤x + y := by
      by_contra! no; nlinarith only [sq_nonneg (x - y), p,
        mul_pos (sub_pos.mpr no) (show 0<2 * t + (x + y) by linarith [a.1, b.1])]
    let s := x + y
    have gap : receipts L H - receipts x y=(s - S) ^ 2 / 2 + (s - S) * (S - (1 - t ^ 2) / 2) := by
      rw [model _ _ pair, model _ _ p, sum]; dsimp [s]; ring
    have pos : 0≤(s - S) * (S - (1 - t ^ 2) / 2) := by
      rcases le_total ((1 - t ^ 2) / 2) (2 * t) with left|right
      · have eq : S=2 * t := max_eq_left left; rw [eq]; apply mul_nonneg <;>
          linarith only [above, left]
      · have eq : S=(1 - t ^ 2) / 2 := max_eq_right right; rw [eq]; simp
    refine ⟨by nlinarith only [gap, pos, sq_nonneg (s - S)], ?_, ?_⟩
    · intro eq; have ss : s=S := by
        by_contra ne; nlinarith only [gap, pos, eq, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      change x + y=S at ss
      have zero : (x - L) * (x - H)=0 := by
        nlinarith only [congrArg (x*·) ss, congrArg (x*·) sum, p, pair]
      rcases mul_eq_zero.mp zero with l|r
      · exact Or.inl ⟨by linarith only [l], by linarith only [l, sum, ss]⟩
      · exact Or.inr ⟨by linarith only [r], by linarith only [r, sum, ss]⟩
    · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩)
      · rfl
      · dsimp [receipts]; ring
  have twin := win t t ⟨⟨tp.le, tu.le⟩,⟨tp.le, tu.le⟩, by ring⟩
  refine ⟨⟨lrange, hrange, pair⟩,⟨hrange, lrange, by rw [mul_comm, pair]⟩, coinc, win, ?_, ?_⟩
  · intro below; by_contra! no; have same := coinc.2 no
    have eq : t=L := by
      have e : S=2 * t := max_eq_left (by linarith); linarith only [sum, same, e]
    exact below.ne (twin.2.2 (Or.inl ⟨eq, eq.trans same⟩))
  · intro low; apply lt_of_le_of_ne twin.1; intro eq
    rcases twin.2.1 eq with ⟨l, h⟩|⟨h, l⟩ <;> exact low.not_ge (coinc.1 (l.symm.trans h))

end MathlibExt.GameTheory.FixedClearanceQuotes
