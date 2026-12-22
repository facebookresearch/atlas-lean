/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Rebates when early returns compete for resale -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CongestedRentalReturn

/-- **Rental profit after voluntary purchase and return.** Independent first-period
values and second-period use values are uniform on the unit interval. An early
return earns a rebate $r$ in that interval, so its probability is $r$. To enroll a
fraction $n$ in the same interval, the lessor charges $1-n+(1+r²)/2$: the cutoff
customer values the second period at the expected better of use and return. The
resale market pays $v-Lnr$ per unit returned. There are no other costs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares payoffs
from unilateral choices. The enrollment and resale market here are specified separately. -/
def receipts (L v n r : ℝ) := n * (1 - n + (1 + r ^ 2) / 2 - r ^ 2) + n * r * (v - L * n * r)

/-- **Crowding in resale links the best early-return rebate to initial enrollment.**
Let the congestion slope $L$ be nonnegative and the resale intercept $v$ lie
strictly between zero and $1+2L$. There is an interior rebate $t$ satisfying
$v=t(1+L(3+t²)/2)$. It uniquely maximizes receipts jointly with enrollment
$N=(3+t²)/4$ against every rebate and every enrollment in the closed unit square.
A higher intercept at the same slope strictly raises both optimal choices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, states the
unilateral comparison principle. The refund and enrollment conclusions are derived here. -/
theorem design (L : ℝ) (slope : 0 ≤ L) :
    let rate := fun t : ℝ => t * (1 + L * (3 + t ^ 2) / 2)
    let N := fun t : ℝ => (3 + t ^ 2) / 4
    let best := fun v n r : ℝ => n ∈ Set.Icc 0 1 ∧ r ∈ Set.Icc 0 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,∀ y ∈ Set.Icc (0 : ℝ) 1, receipts L v x y≤receipts L v n r
    (∀ v ∈ Set.Ioo (0 : ℝ) (1 + 2 * L),∃ t ∈ Set.Ioo (0 : ℝ) 1, rate t=v ∧
      ∀ n r, best v n r ↔ n=N t ∧ r=t) ∧
      ∀ v w n r m s, v<w → best v n r → best w m s →
        v ∈ Set.Ioo 0 (1 + 2 * L) → w ∈ Set.Ioo 0 (1 + 2 * L) → n<m ∧ r<s := by
  intro rate N best
  have increasing : StrictMono rate := by
    intro x y lt; dsimp [rate]
    have cub : x ^ 3<y ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) lt
    nlinarith only [lt, mul_nonneg slope (sub_nonneg.mpr cub.le),
      mul_nonneg slope (sub_nonneg.mpr lt.le)]
  have solve v (lim : v ∈ Set.Ioo 0 (1 + 2 * L)) : ∃ t ∈ Set.Ioo (0 : ℝ) 1, rate t=v ∧
      ∀ n r, best v n r ↔ n=N t ∧ r=t := by
    have cover := intermediate_value_Icc (f := rate) (show (0 : ℝ)≤1 by norm_num)
      (by dsimp [rate]; fun_prop)
    have lo : rate 0=0 := by dsimp [rate]; ring
    have hi : rate 1=1 + 2 * L := by dsimp [rate]; ring
    obtain ⟨t, ht, price⟩ := cover (show v ∈ Set.Icc (rate 0) (rate 1) by
      rw [lo, hi]; exact ⟨lim.1.le, lim.2.le⟩)
    have interior : t ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · apply increasing.lt_iff_lt.mp; rw [lo, price]; exact lim.1
      · apply increasing.lt_iff_lt.mp; rw [hi, price]; exact lim.2
    have pos : 0<N t := by dsimp [N]; positivity
    have size : N t ∈ Set.Icc 0 1 := ⟨pos.le, by
      dsimp [N]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1 + t by linarith [ht.1])]⟩
    have gap x y : receipts L v (N t) t - receipts L v x y=
        (x - N t) ^ 2 + x * (y - t) ^ 2 / 2 + L * (x * y - N t * t) ^ 2 := by
      rw [← price]; dsimp [receipts, N, rate]; ring
    have optimal : best v (N t) t := by
      refine ⟨size, ht, ?_⟩; intro x hx y _; have g := gap x y
      nlinarith only [g, sq_nonneg (x - N t), mul_nonneg hx.1 (sq_nonneg (y - t)),
        mul_nonneg slope (sq_nonneg (x * y - N t * t))]
    refine ⟨t, interior, price, ?_⟩; intro n r; constructor
    · rintro ⟨hn, _, opt⟩; have better := opt _ size _ ht; have g := gap n r
      have eq : n=N t := by
        by_contra ne; nlinarith only [better, g, sq_pos_of_ne_zero (sub_ne_zero.mpr ne),
          mul_nonneg hn.1 (sq_nonneg (r - t)), mul_nonneg slope (sq_nonneg (n * r - N t * t))]
      subst n; refine ⟨rfl, ?_⟩; by_contra ne
      nlinarith only [better, g, mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)),
        mul_nonneg slope (sq_nonneg (N t * r - N t * t))]
    · rintro ⟨rfl, rfl⟩; exact optimal
  refine ⟨solve, ?_⟩; intro v w n r m s lt hv hw lv lw
  obtain ⟨a, ha, eq, oa⟩ := solve v lv; obtain ⟨b, hb, eq', ob⟩ := solve w lw
  obtain ⟨na, ra⟩ := (oa _ _).1 hv; obtain ⟨mb, sb⟩ := (ob _ _).1 hw
  rw [na, ra, mb, sb]
  have ab : a<b := increasing.lt_iff_lt.mp (by rwa [eq, eq'])
  exact ⟨by dsimp [N]; nlinarith only [mul_pos (sub_pos.mpr ab) (add_pos ha.1 hb.1)], ab⟩

end MathlibExt.GameTheory.CongestedRentalReturn
