/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Flat tolls on a service-voucher circuit -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RotatingServiceExchangeRates

/-- **Balance after one trip through two toll desks.** Along two consecutive arcs
of a service-voucher circuit credit multiplies by $A$ and $B$, both above one.
At the end of each arc deduct its flat toll, respectively $x,y$. A customer
starts in the first arc with credit $v$ at a point already a factor $u$ beyond
the preceding desk, $1≤u≤A$. The trip ends at the same point. Within an arc
credits multiply, not add; all balances are reckoned in the local service unit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
payoffs. The voucher circuit and toll accounting are defined here. -/
def lap (A B x y u v : ℝ) := ((v * (A / u) - x) * B - y) * u

/-- **The cheapest tolls preventing a gain everywhere charge each arc its own growth.**
At any point on either arc an entrant may bring up to one local credit. Rule out
a gain on a full circuit for every such entry. For gross arc factors $A,B>1$,
the unique nonnegative tolls minimizing total face value are $A-1,B-1$. Of all
desk placements splitting the same total growth $P²$, $P>1$, the unique best
pair of growth factors is $P,P$, even when tolls can differ. Testing only one
of the two desks misses a profitable trip for some nonnegative toll schedule.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies comparison
with a deviation. The toll design and placement claims are derived here. -/
theorem tolls (A B : ℝ) (ha : 1 < A) (hb : 1 < B) :
    let secure := fun X Y x y : ℝ => 0≤x ∧ 0≤y ∧ ∀ v ∈ Set.Icc (0 : ℝ) 1,
      (∀ u ∈ Set.Icc 1 X, lap X Y x y u v≤v) ∧ (∀ u ∈ Set.Icc 1 Y, lap Y X y x u v≤v)
    (∀ x y, secure A B x y ↔ 0≤x ∧ 0≤y ∧ A * B - 1≤B * x + y ∧ A * B - 1≤x + A * y) ∧
      secure A B (A - 1) (B - 1) ∧
      (∀ x y, secure A B x y → A + B - 2≤x + y ∧ (A + B - 2=x + y ↔ x=A - 1 ∧ y=B - 1)) ∧
      (∃ x y, 0≤x ∧ 0≤y ∧ lap A B x y 1 1≤1 ∧ 1<lap B A y x 1 1) ∧
        ∀ P : ℝ, 1<P → A * B=P ^ 2 →
          2 * (P - 1)≤A + B - 2 ∧ (2 * (P - 1)=A + B - 2 ↔ A=P ∧ B=P) := by
  intro secure; have ap : 0<A := by linarith
  have bp : 0<B := by linarith
  have ab : 0<A * B - 1 := by nlinarith only [mul_lt_mul_of_pos_right ha bp, hb]
  have formula X Y x y u v (un : u≠0) : lap X Y x y u v=v * X * Y - u * (Y * x + y) := by
    dsimp [lap]; field_simp; ring
  have cert x y : secure A B x y ↔ 0≤x ∧ 0≤y ∧ A * B - 1≤B * x + y ∧ A * B - 1≤x + A * y := by
    constructor
    · rintro ⟨xn, yn, all⟩; have z := all 1 ⟨by norm_num, le_rfl⟩
      have l := z.1 1 ⟨le_rfl, ha.le⟩; have r := z.2 1 ⟨le_rfl, hb.le⟩
      rw [formula _ _ _ _ _ _ one_ne_zero] at l r; exact ⟨xn, yn, by linarith, by linarith⟩
    · rintro ⟨xn, yn, l, r⟩; refine ⟨xn, yn, ?_⟩; intro v hv
      have loss := mul_le_mul_of_nonneg_right hv.2 ab.le
      constructor
      · intro u hu; rw [formula _ _ _ _ _ _ (by linarith [hu.1])]
        nlinarith only [loss, l, mul_nonneg (sub_nonneg.mpr hu.1) (ab.le.trans l)]
      · intro u hu; rw [formula _ _ _ _ _ _ (by linarith [hu.1])]
        nlinarith only [loss, r, mul_nonneg (sub_nonneg.mpr hu.1) (ab.le.trans r)]
  refine ⟨cert, (cert _ _).2 ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · intro x y ok; obtain ⟨_, _, l, r⟩ := (cert _ _).1 ok
    have l' := mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr l)
    have r' := mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr r)
    have bound : A + B - 2≤x + y := by
      by_contra! bad; nlinarith only [l', r', mul_pos ab (sub_pos.mpr bad)]
    refine ⟨bound, ?_, ?_⟩
    · intro eq; have balance : B * x + y=A * B - 1 := by
        by_contra ne; have e := lt_of_le_of_ne l (Ne.symm ne)
        nlinarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr e), r', congrArg ((A * B - 1)*·) eq]
      have key : (B - 1) * (x - (A - 1))=0 := by nlinarith only [balance, eq]
      have same := (mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr hb.ne')
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨l, r⟩; linarith
  · let x := (A * B - 1) / B; have e : x * B=A * B - 1 := div_mul_cancel₀ _ bp.ne'
    have xp : 0<x := div_pos ab bp
    refine ⟨x, 0, xp.le, le_rfl, ?_, ?_⟩ <;> rw [formula _ _ _ _ _ _ one_ne_zero]
    · linarith only [e]
    · nlinarith only [e, mul_pos xp (sub_pos.mpr hb)]
  · intro P pp same
    have gap : A * (A + B - 2 * P)=(A - P) ^ 2 := by nlinarith only [same]
    refine ⟨?_, ?_, ?_⟩
    · by_contra! bad; nlinarith only [gap, sq_nonneg (A - P),
        mul_neg_of_pos_of_neg ap (show A + B - 2 * P<0 by linarith)]
    · intro e; have eq : A=P := by
        by_contra ne; nlinarith only [gap, congrArg (A*·) e, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      refine ⟨eq, by linarith⟩
    · rintro ⟨e, f⟩; linarith

end MathlibExt.GameTheory.RotatingServiceExchangeRates
