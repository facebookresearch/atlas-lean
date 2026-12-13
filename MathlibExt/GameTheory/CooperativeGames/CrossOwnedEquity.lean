/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Cross-owned firms under a transfer of net operating assets -/

@[expose] public section
namespace MathlibExt.GameTheory.CrossOwnedEquity

/-- **Simultaneous limited-liability accounts of two firms.** Net operating assets after
fixed debt are $t$ and $K-t$. The first firm owns fraction $r$ of the second firm's
equity, and the second owns fraction $s$ of the first's. Each reports the nonnegative
part of its own net assets plus its stake at the other's reported value. Net operating
assets may be negative; outsiders hold the portions of shares not held by the other firm.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes assets
and creditors' claims. The interlocking equity accounts are defined here. -/
def accounts (K r s t x y : ℝ) := x=max (t + r * y) 0 ∧ y=max (K - t + s * x) 0

/-- **Consolidated and gross equity respond differently to a transfer.** For $K>0$ and
ownership fractions $0<r,s<1$, put $D=1-rs$, $L=-rK/(1-r)$ and $H=K/(1-s)$. The two
accounts have exactly one solution for every real transfer position $t$. Below $L$ it
is $(0,K-t)$; above $H$ it is $(t,0)$. Between the thresholds, including both ends,
it is $((rK+(1-r)t)/D,(K-(1-s)t)/D)$. The value of shares in outside hands equals $K$
exactly on this closed interval and strictly exceeds it off the interval. Within the
interval a transfer from position $t$ to $u$ changes the sum of gross equity values by
$(s-r)(u-t)/D$, although outside equity does not change.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns limited
assets. The transfer thresholds and gross versus outside holdings are proved here. -/
theorem transfer (K r s : ℝ) (capital : 0 < K) (first : r ∈ Set.Ioo 0 1)
    (second : s ∈ Set.Ioo 0 1) :
    let D := 1 - r * s; let L := -(r * K) / (1 - r); let H := K / (1 - s)
    let A := fun t => (r * K + (1 - r) * t) / D; let B := fun t => (K - (1 - s) * t) / D
    let X := fun t => if t<L then 0 else if H<t then t else A t
    let Y := fun t => if t<L then K - t else if H<t then 0 else B t
    let outside := fun t => (1 - s) * X t + (1 - r) * Y t
    (∀ t x y, accounts K r s t x y ↔ x=X t ∧ y=Y t) ∧
      (∀ t, (outside t=K ↔ t ∈ Set.Icc L H) ∧ (t ∉ Set.Icc L H → K<outside t)) ∧
      ∀ t ∈ Set.Icc L H,∀ u ∈ Set.Icc L H,
        (X u + Y u) - (X t + Y t)=(s - r) * (u - t) / D := by
  intro D L H A B X Y outside
  have rp := first.1; have sp := second.1
  have dr := sub_pos.mpr first.2; have ds := sub_pos.mpr second.2
  have dp : 0<D := by dsimp [D]; nlinarith only [mul_pos rp ds, first.2]
  have lh : L<0 := div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos rp capital)) dr
  have hk : 0<H := div_pos capital ds
  have ax t : A t * D=r * K + (1 - r) * t := div_mul_cancel₀ _ dp.ne'
  have byD t : B t * D=K - (1 - s) * t := div_mul_cancel₀ _ dp.ne'
  have cleared t : A t=t + r * B t ∧ B t=K - t + s * A t := by
    constructor
    · apply mul_right_cancel₀ dp.ne'; dsimp [D] at *; linear_combination ax t - r * byD t
    · apply mul_right_cancel₀ dp.ne'; dsimp [D] at *; linear_combination byD t - s * ax t
  have live t (ht : t ∈ Set.Icc L H) : X t=A t ∧ Y t=B t := by
    simp [X, Y, not_lt.mpr ht.1, not_lt.mpr ht.2]
  have settles t : accounts K r s t (X t) (Y t) := by
    by_cases l : t<L
    · have le := (lt_div_iff₀ dr).1 l; have neg := l.trans lh
      simp only [accounts, X, Y, ite_eq_left l, mul_zero, add_zero]
      rw [max_eq_right (by linarith only [le]), max_eq_left (by linarith only [capital, neg])]
      exact ⟨rfl, rfl⟩
    · by_cases h : H<t
      · have hi := (div_lt_iff₀ ds).1 h; have pos := hk.trans h
        simp [accounts, X, Y, l, h, max_eq_left pos.le,
          max_eq_right (show K - t + s * t≤0 by linarith only [hi])]
      · have ht : t ∈ Set.Icc L H := ⟨le_of_not_gt l, le_of_not_gt h⟩
        have aa : 0 ≤ A t := div_nonneg (by linarith only [(div_le_iff₀ dr).1 ht.1]) dp.le
        have bb : 0 ≤ B t := div_nonneg (by linarith only [(le_div_iff₀ ds).1 ht.2]) dp.le
        dsimp only [accounts]; rw [(live t ht).1, (live t ht).2,← (cleared t).1,← (cleared t).2]
        simp [max_eq_left aa, max_eq_left bb]
  have bound (a b k d : ℝ) (pos : 0<k) :
      |max (d + k * a) 0 - max (d + k * b) 0| ≤ k*|a - b| := by
    have h := abs_max_sub_max_le_abs (d + k * a) (d + k * b) 0
    rwa [show (d + k * a) - (d + k * b)=k * (a - b) by ring, abs_mul, abs_of_pos pos] at h
  refine ⟨?_, ?_, ?_⟩
  · intro t x y; constructor
    · rintro ⟨ex, ey⟩; obtain ⟨fx, fy⟩ := settles t
      have bx : |x - X t| ≤ r*|y - Y t| := by
        conv_lhs => rw [ex, fx]
        exact bound _ _ _ _ rp
      have by' : |y - Y t| ≤ s*|x - X t| := by
        conv_lhs => rw [ey, fy]
        exact bound _ _ _ _ sp
      have neq : x=X t := by
        by_contra ne; have prod := mul_pos dp (abs_pos.mpr (sub_ne_zero.mpr ne))
        dsimp [D] at prod; nlinarith only [prod, bx, mul_le_mul_of_nonneg_left by' rp.le]
      rw [neq, sub_self, abs_zero, mul_zero] at by'
      exact ⟨neq, sub_eq_zero.mp (abs_nonpos_iff.mp by')⟩
    · rintro ⟨rfl, rfl⟩; exact settles t
  · intro t; by_cases ht : t ∈ Set.Icc L H
    · have eq : outside t=K := by
        dsimp only [outside]; rw [(live _ ht).1, (live _ ht).2]; apply mul_right_cancel₀ dp.ne'
        dsimp [D] at *; linear_combination (1 - s) * ax t + (1 - r) * byD t
      simp [eq, ht]
    · have more : K<outside t := by
        by_cases l : t<L
        · simp only [outside, X, Y, ite_eq_left l, mul_zero, zero_add]
          linarith only [(lt_div_iff₀ dr).1 l]
        · have h : H<t := lt_of_not_ge (fun le => ht ⟨le_of_not_gt l, le⟩)
          simp only [outside, X, Y, ite_eq_right l, ite_eq_left h, mul_zero, add_zero]
          linarith only [(div_lt_iff₀ ds).1 h]
      simp [ht, more, more.ne']
  · intro t ht u hu; rw [(live _ ht).1, (live _ ht).2, (live _ hu).1, (live _ hu).2]
    apply (eq_div_iff dp.ne').2; linear_combination ax u + byD u - ax t - byD t

end MathlibExt.GameTheory.CrossOwnedEquity
