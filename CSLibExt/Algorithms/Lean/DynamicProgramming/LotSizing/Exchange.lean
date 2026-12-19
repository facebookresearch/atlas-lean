/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The carry-or-reorder exchange

At the end of a normalized prefix let its last lot carry `s` units into the next period,
which orders `q`. Moving all of `q` backward into the preceding lot or moving all of `s`
forward gives the same final inventory. One move does not increase cost. Positive setup
fees are not duplicated in this comparison, including when the preceding lot has zero
demand or one of the two quantities is zero.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.LotSizing
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Append a period to an existing lot without making a new order.**

Source: merge side of the zero-inventory exchange. -/
def Lot.grow (b : Lot K) (p : Period K) : Lot K := ⟨b.first,b.later++[p]⟩

/-- **Nonnegative demands give nonnegative total demand on any block.** If every period of `ps`
satisfies `Good`, then `0 ≤ need ps`.

Source: summation over original periods. -/
theorem need_nonneg {ps : List (Period K)} (ok : ∀ p ∈ ps, Good p) : 0 ≤ need ps := by
  induction ps with
  | nil => simp [need]
  | cons x ps ih => exact add_nonneg (ok x (.head _)).1 (ih (fun p m => ok p (.tail _ m)))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem carry_affine (ps : List (Period K)) (z : K) :
    carry ps z = carry ps 0 + (ps.map Period.hold).sum*z := by
  induction ps with
  | nil => simp [carry]
  | cons p ps ih => simp only [carry,List.map_cons,List.sum_cons]; rw [ih]; ring

omit [IsStrictOrderedRing K] in
/-- **Lot cost is affine in its terminal stock, apart from activation.** The slope is
the old price plus all intervening holding rates. The intercept
`b.first.price * need b.rows + carry b.rows 0` excludes setup.

Source: linear holding and procurement charges applied to a carried unit. -/
theorem Lot.bill_affine (b : Lot K) (z : K) : b.bill z =
    FixedCharge.fee b.first.setup (need b.rows+z) +
      (b.first.price * need b.rows + carry b.rows 0) + b.rate*z := by
  rw [Lot.bill,carry_affine b.rows z]; unfold Lot.rate; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem carry_snoc (ps : List (Period K)) (p : Period K) (z : K) :
    carry (ps++[p]) z = carry ps (p.demand+z) + p.hold*z := by
  induction ps with
  | nil => simp [carry,need]
  | cons a ps ih => simp [carry,need,ih,List.sum_append,add_assoc]

omit [IsStrictOrderedRing K] in
/-- **Cost of merging the next period into a lot.** Merging `p` into `b` costs
`(b.grow p).bill z = b.bill (p.demand + z) + p.hold * z`. The old lot carries `p.demand + z`
out of its last period, and `z` is held once more at the end of `p`.

Source: exact bill identity for the merge move. -/
theorem Lot.bill_grow (b : Lot K) (p : Period K) (z : K) :
    (b.grow p).bill z = b.bill (p.demand+z) + p.hold*z := by
  change FixedCharge.fee b.first.setup (need (b.rows++[p])+z) +
      b.first.price*(need (b.rows++[p])+z) + carry (b.rows++[p]) z = _
  have d : need (b.rows++[p]) = need b.rows+p.demand := by simp [need,add_assoc]
  rw [carry_snoc,d,Lot.bill]; simp [add_assoc]

omit [IsStrictOrderedRing K] in
/-- **A new singleton lot buys exactly its demand and terminal stock.**
`(Lot.mk p []).bill z = charge p (p.demand + z) z`: the one-period lot at `p` costs the charge
for ordering `p.demand + z` and ending with `z`.

Source: literal period-charge identity. -/
theorem bill_one (p : Period K) (z : K) : (Lot.mk p []).bill z = charge p (p.demand+z) z := by
  simp [Lot.bill,Lot.rows,charge,carry,need]

-- Both alternatives preserve the same demand and stock balance. This does not assert that all
-- optimal executions have zero inventory when ordering.
/-- **The zero-inventory exchange at a single boundary.** If the periods of `b` and the period `p`
satisfy `Good`, `0 ≤ s`, `0 ≤ q` and `s + q = p.demand + z`, then extending `b` by `p`
(`(b.grow p).bill z`), or closing `b` at zero stock and opening a lot at `p`
(`b.bill 0 + (Lot.mk p []).bill z`), costs at most `b.bill s + charge p q z`.

Source: direct fixed-setup exchange for the ATLAS Wagner–Whitin roadmap model. -/
theorem exchange_boundary (b : Lot K) (p : Period K) {s q z : K} (old : ∀ x ∈ b.rows, Good x)
    (new : Good p) (hs : 0 ≤ s) (hq : 0 ≤ q) (bal : s + q = p.demand + z) :
    (b.grow p).bill z ≤ b.bill s + charge p q z ∨
    b.bill 0 + (Lot.mk p []).bill z ≤ b.bill s + charge p q z := by
  let d := need b.rows
  have pivot := FixedCharge.exchange (d := d) (s := s) (q := q) (a := b.rate) (b := p.price)
    (need_nonneg old) hs hq (old b.first (.head _)).2.1 new.2.1
  rw [Lot.bill_grow,bill_one,← bal]; simp only [Lot.bill_affine,charge,add_zero,mul_zero]
  dsimp [d] at pivot; rw [← add_assoc (need b.rows) s q]
  rcases pivot with moveLeft|moveRight
  · left; linarith
  · right; linarith

end Cslib.Algorithms.Lean.LotSizing
