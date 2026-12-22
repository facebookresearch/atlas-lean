/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Two-period minimum purchases with a make-up entitlement -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MakeupQuantityContract

/-- **Two-period bill with carryforward but no carryback.** The buyer pays $p$ per unit
on the same committed quantity $m$ in each period. Spot overage costs one per unit.
Given demands $a,b$ in time order, each unused first-period contract unit adds $g$
units to the second-period entitlement. There is no cash rebate for unused units at
the end. In particular, exchanging the two demands need not leave this bill unchanged.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, considers stocking for
uncertain demand. This minimum-purchase contract and the make-up right are defined here. -/
def bill (p g m a b : ℝ) := 2 * p * m + max 0 (a - m) + max 0 (b - m - g * max 0 (m - a))

/-- **The ordering frequency creates two distinct commitment-price thresholds.** Demand
is $l$ once and $h$ once, with $0≤l<h$ and low demand first with frequency $0<q<1$.
Assume $0<p<1$ and $0<g≤1$. Choose $m$ between zero and the larger demand. Put
$k=(h+gl)/(1+g)$, $A=2p-1-qg$ and $B=2p-1+q$. No $m<l$ is optimal. On $[l,k]$ the
bill's slope is $A$ and on $[k,h]$ it is $B$. Consequently the whole minimizing set
is $\{l\}$ if $A>0$, $[l,k]$ if $A=0$, $\{k\}$ if $A<0<B$, $[k,h]$ if $B=0$, and
$\{h\}$ if $B<0$. These statements include zero low demand and full carryforward.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, poses an inventory
choice. The two-order contract valuation and its minimizing bands are derived here. -/
theorem choice (l h q g p : ℝ) (low : 0 ≤ l) (spread : l < h) (freq : q ∈ Set.Ioo 0 1)
    (carry : g ∈ Set.Ioc 0 1) (rate : p ∈ Set.Ioo 0 1) :
    let k := (h + g * l) / (1 + g); let A := 2 * p - 1 - q * g; let B := 2 * p - 1 + q
    let C := fun m => q * bill p g m l h + (1 - q) * bill p g m h l
    let opt := fun m => m ∈ Set.Icc 0 h ∧ ∀ y ∈ Set.Icc 0 h, C m ≤ C y
    l < k ∧ k < h ∧ A < B ∧
      (∀ x ∈ Set.Icc l k, C x - C l=A * (x - l)) ∧ (∀ x ∈ Set.Icc k h, C x - C k=B * (x - k)) ∧
      (∀ x, opt x ↔ x ∈ Set.Icc l h ∧ C x ≤ C l ∧ C x ≤ C k ∧ C x ≤ C h) ∧
      (opt l ↔ 0 ≤ A) ∧ (opt k ↔ A ≤ 0 ∧ 0 ≤ B) ∧ (opt h ↔ B ≤ 0) := by
  intro k A B C opt
  have gp := carry.1; have qp := freq.1; have pos : 0 < 1 + g := by linarith
  have kl : l < k := (lt_div_iff₀ pos).2 (by linarith only [spread])
  have kh : k < h := (div_lt_iff₀ pos).2 (by nlinarith only [mul_pos gp (sub_pos.mpr spread)])
  have eq : k * (1 + g)=h + g * l := div_mul_cancel₀ _ pos.ne'
  have ab : A < B := by dsimp [A, B]; nlinarith only [qp, mul_pos qp gp]
  let a := fun x : ℝ => 2 * p * x + l + h - 2 * x
  let b := fun x : ℝ => A * x + q * (h + g * l) + (1 - q) * h
  let c := fun x : ℝ => B * x + (1 - q) * h
  have small x (xl : x ≤ l) : C x=a x := by
    dsimp [C, bill, a]; rw [max_eq_right (sub_nonneg.mpr xl), max_eq_left (sub_nonpos.mpr xl),
      max_eq_right (sub_nonneg.mpr (xl.trans spread.le)),
      max_eq_left (sub_nonpos.mpr (xl.trans spread.le))]
    simp only [mul_zero, sub_zero, max_eq_right (sub_nonneg.mpr xl),
      max_eq_right (sub_nonneg.mpr (xl.trans spread.le))]; ring
  have base x (lx : l ≤ x) (xh : x ≤ h) :
      C x=2 * p * x + q * max 0 (h - x - g * (x - l)) + (1 - q) * (h - x) := by
    dsimp only [C, bill]; rw [max_eq_left (sub_nonpos.mpr lx), max_eq_right (sub_nonneg.mpr lx),
      max_eq_right (sub_nonneg.mpr xh), max_eq_left (sub_nonpos.mpr xh)]
    simp only [mul_zero, sub_zero, max_eq_left (sub_nonpos.mpr lx)]; ring
  have mid x (hx : x ∈ Set.Icc l k) : C x=b x := by
    rw [base x hx.1 (hx.2.trans kh.le),
      max_eq_right (by linarith only [eq, mul_le_mul_of_nonneg_right hx.2 pos.le])]
    dsimp [b, A]; ring
  have last x (hx : x ∈ Set.Icc k h) : C x=c x := by
    rw [base x (kl.le.trans hx.1) hx.2,
      max_eq_left (by linarith only [eq, mul_le_mul_of_nonneg_right hx.1 pos.le])]
    dsimp [c, B]; ring
  have neg : 2 * p - 2 < 0 := by linarith [rate.2]
  have before x y (xy : x ≤ l) (hy : y ≤ l) : C x - C y=(2 * p - 2) * (x - y) := by
    rw [small _ xy, small _ hy]; dsimp [a]; ring
  have middle x y (xx : x ∈ Set.Icc l k) (yy : y ∈ Set.Icc l k) : C x - C y=A * (x - y) := by
    rw [mid _ xx, mid _ yy]; dsimp [b]; ring
  have after' x y (xx : x ∈ Set.Icc k h) (yy : y ∈ Set.Icc k h) : C x - C y=B * (x - y) := by
    rw [last _ xx, last _ yy]; dsimp [c]; ring
  have ll : l ∈ Set.Icc l k := ⟨le_rfl, kl.le⟩; have kk : k ∈ Set.Icc l k := ⟨kl.le, le_rfl⟩
  have hh : h ∈ Set.Icc k h := ⟨kh.le, le_rfl⟩; have ks : k ∈ Set.Icc k h := ⟨le_rfl, kh.le⟩
  have below x (xl : x < l) : C l < C x := by
    linarith only [before l x le_rfl xl.le, mul_neg_of_neg_of_pos neg (sub_pos.mpr xl)]
  have anchor (x : ℝ) : opt x ↔ x ∈ Set.Icc l h ∧ C x ≤ C l ∧ C x ≤ C k ∧ C x ≤ C h := by
    constructor
    · rintro ⟨hx, all⟩; have el := all l ⟨low, spread.le⟩
      exact ⟨⟨le_of_not_gt (fun z => (below _ z).not_ge el), hx.2⟩, el,
        all k ⟨low.trans kl.le, kh.le⟩, all h ⟨low.trans spread.le, le_rfl⟩⟩
    · rintro ⟨hx, u, v, w⟩; refine ⟨⟨low.trans hx.1, hx.2⟩, ?_⟩; intro y hy
      by_cases early : y < l
      · exact u.trans (below _ early).le
      have yl := le_of_not_gt early
      rcases le_or_gt y k with yk|yk
      · rcases le_total 0 A with z|z
        · linarith only [u, middle y l ⟨yl, yk⟩ ll, mul_nonneg z (sub_nonneg.mpr yl)]
        · linarith only [v, middle y k ⟨yl, yk⟩ kk,
            mul_nonneg_of_nonpos_of_nonpos z (sub_nonpos.mpr yk)]
      · rcases le_total 0 B with z|z
        · linarith only [v, after' y k ⟨yk.le, hy.2⟩ ks, mul_nonneg z (sub_nonneg.mpr yk.le)]
        · linarith only [w, after' y h ⟨yk.le, hy.2⟩ hh,
            mul_nonneg_of_nonpos_of_nonpos z (sub_nonpos.mpr hy.2)]
  have segment {x y u t : ℝ} (tp : 0 < t) (e : x - y=u * t) :
      (x ≤ y ↔ u ≤ 0) ∧ (y ≤ x ↔ 0 ≤ u) := by
    constructor
    · rw [← sub_nonpos, e]; constructor
      · intro a; by_contra! b; exact (mul_pos b tp).not_ge a
      · exact fun a => mul_nonpos_of_nonpos_of_nonneg a tp.le
    · rw [← sub_nonneg, e]; constructor
      · intro a; by_contra! b; exact (mul_neg_of_neg_of_pos b tp).not_ge a
      · exact fun a => mul_nonneg a tp.le
  have left := segment (sub_pos.mpr kl) (middle k l kk ll)
  have right := segment (sub_pos.mpr kh) (after' h k hh ks)
  refine ⟨kl, kh, ab, fun x hx => middle _ _ hx ll, fun x hx => after' _ _ hx ks,
    anchor, ?_, ?_, ?_⟩
  · rw [anchor]; constructor
    · intro e; exact left.2.1 e.2.2.1
    · intro a; have e := left.2.2 a
      exact ⟨⟨le_rfl, spread.le⟩, le_rfl, e, e.trans (right.2.2 (a.trans ab.le))⟩
  · rw [anchor]; exact ⟨fun e => ⟨left.1.1 e.2.1, right.2.1 e.2.2.2⟩,
      fun ⟨a, b⟩ => ⟨⟨kl.le, kh.le⟩, left.1.2 a, le_rfl, right.2.2 b⟩⟩
  · rw [anchor]; constructor
    · intro e; exact right.1.1 e.2.2.1
    · intro b; have e := right.1.2 b
      exact ⟨⟨spread.le, le_rfl⟩, e.trans (left.1.2 (ab.le.trans b)), e, le_rfl⟩

end MathlibExt.GameTheory.MakeupQuantityContract
