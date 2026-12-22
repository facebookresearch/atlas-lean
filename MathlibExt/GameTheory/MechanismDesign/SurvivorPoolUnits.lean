/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Dependence-neutral units in a two-member survivor pool -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SurvivorPoolUnits

/-- **Expected first-member payout in a two-member pool of unit size.** Write $p,q$ for
marginal survival probabilities and $z$ for joint survival. Only survivors receive a
payment. A sole survivor receives everything; the pool pays nothing if neither survives.
The first member supplies share $f$ of the capital but buys $k$ times as many payout
units per contributed dollar as the second. When both survive the first member thus
receives $kf/(kf+1-f)$ of the pool.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, describes sharing a
common sum. The survival-contingent unit schedule is defined here. -/
def firstPay (p z f k : ℝ) := p - z + z * (k * f / (k * f + 1 - f))

/-- **Fairness at two joint survival rates determines both capital and units.** Fix
$0<p,q<1$, positive unit multiplier $k$, and $0<f<1$. Fairness means that the expected
first payout is $f$ times the aggregate expected payout, not $f$ times the original pool.
Any two distinct feasible joint survival rates suffice for this to hold at every rate.
The unique capital fraction is $p/(p+q)$, but the first member's share when both survive
is $q/(p+q)$, and its multiplier per contributed dollar is $(q/p)^2$. In particular,
equal units per dollar can be robustly fair only at equal survival probabilities. The
feasible endpoints are the nonnegative part of $p+q-1$ and the lesser of $p$ and $q$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns a two-person
split. The capital fraction and dependence-neutral unit multiplier are proved here. -/
theorem robustUnits (p q f k : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (share : f ∈ Set.Ioo 0 1) (units : 0 < k) :
    let L := max 0 (p + q - 1); let H := min p q; let joint := Set.Icc L H
    let fair := fun z => firstPay p z f k=f * (p + q - z)
    L < H ∧ (∀ x ∈ joint,∀ y ∈ joint, x ≠ y →
      ((fair x ∧ fair y) ↔ f=p / (p + q) ∧ k=(q / p) ^ 2)) ∧
      ((∀ z ∈ joint, fair z) ↔ f=p / (p + q) ∧ k=(q / p) ^ 2) ∧
      ((∀ z ∈ joint, fair z) → k * f / (k * f + 1 - f)=q / (p + q) ∧ (k=1 ↔ p=q)) := by
  intro L H joint fair
  have ends : L < H := max_lt (lt_min hp.1 hq.1) (lt_min (by linarith [hq.2]) (by linarith [hp.2]))
  have sum := add_pos hp.1 hq.1
  have den : 0 < k * f + 1 - f := by linarith only [mul_pos units share.1, share.2]
  let a := k * f / (k * f + 1 - f)
  have linear z : fair z ↔ p - f * (p + q) + (a + f - 1) * z=0 := by
    dsimp [fair, firstPay, a]; constructor <;> intro h <;> linarith only [h]
  have all (s : f=p / (p + q)) (e : k=(q / p) ^ 2) : a=q / (p + q) ∧ ∀ z, fair z := by
    have A : a=q / (p + q) := by
      dsimp [a]; rw [div_eq_div_iff den.ne' sum.ne']
      rw [s, e]; field_simp [hp.1.ne', sum.ne']; ring
    refine ⟨A, ?_⟩; intro z; rw [linear, A, s]; field_simp [sum.ne']; ring
  have two x y (ne : x ≠ y) : (fair x ∧ fair y) ↔ f=p / (p + q) ∧ k=(q / p) ^ 2 := by
    constructor
    · rintro ⟨hx, hy⟩; rw [linear] at hx hy
      have par : (a + f - 1) * (x - y)=0 := by linarith only [hx, hy]
      have slope := (mul_eq_zero.mp par).resolve_right (sub_ne_zero.mpr ne)
      have F : f * (p + q)=p := by
        linarith only [hx, show (a + f - 1) * x=0 by rw [slope, zero_mul]]
      have fs := (eq_div_iff sum.ne').2 F
      have A := div_mul_cancel₀ (k * f) den.ne'; change a * (k * f + 1 - f)=k * f at A
      rw [show a=1 - f by linarith only [slope], fs] at A
      field_simp [sum.ne'] at A
      refine ⟨fs, ?_⟩; field_simp [hp.1.ne']; linarith only [A]
    · rintro ⟨f, k⟩; exact ⟨(all f k).2 x, (all f k).2 y⟩
  have eqv : (∀ z ∈ joint, fair z) ↔ f=p / (p + q) ∧ k=(q / p) ^ 2 := by
    constructor
    · intro h; exact (two L H ends.ne).1 ⟨h L ⟨le_rfl, ends.le⟩, h H ⟨ends.le, le_rfl⟩⟩
    · rintro ⟨s, e⟩ z _; exact (all s e).2 z
  refine ⟨ends, fun x _ y _ ne => two x y ne, eqv, ?_⟩; intro h; obtain ⟨s, e⟩ := eqv.1 h
  refine ⟨(all s e).1, ?_⟩; rw [e]; constructor
  · intro z; have same : q / p=1 := by nlinarith only [z, div_pos hq.1 hp.1]
    have := (div_eq_iff hp.1.ne').1 same; linarith only [this]
  · rintro rfl; simp [hp.1.ne']

end MathlibExt.GameTheory.SurvivorPoolUnits
