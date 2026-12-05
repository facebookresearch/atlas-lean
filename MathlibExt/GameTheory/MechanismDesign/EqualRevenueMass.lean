/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

@[expose] public section

/-! # The maximal feasible equal-revenue mass

Let `P : ℝ → ℝ` satisfy `P p ≤ 1` at every price `p > 1` (for instance the probability that no
buyer of a fixed family accepts price `p`). For a mass `b ≥ 0` put

`H b p = p (1 - (p / (p + b)) P(p))`,

which is the expected receipt at `p > 1` when `P(p)` is the refusal probability of all other
buyers and the independent additional buyer has refusal probability `p / (p + b)`. If some `b₀ ≥ 0`
keeps `H b₀ p ≤ 1` at every price `p > 1`, then `exists_maximal_mass` gives the largest such
mass `b ≥ b₀`:

* `H b p ≤ 1` for every `p > 1` (feasibility);
* for every `η > 0` some price `p > 1` has `1 - η ≤ H b p` (the supremum of revenue is `1`);
* every mass `b' > b` has `1 < H b' p` at some price `p > 1` (maximality);
* `b ≤ 1` (`le_one_of_feasible`).

No continuity of `P`, positivity of `P`, or attainment is assumed, and a revenue-maximizing
price need not exist: for `P ≡ 1` the maximal mass is `1` and `H 1 p = p / (p + 1) < 1` at every
price. The mass is the supremum of the feasible masses; it is feasible because adding mass raises
revenue by at most the added amount (`eqRevH_sub_le`).

This is a normalization used when reducing the anonymous-pricing bound of Jin, Lu, Qi, Tang and
Xiao (arXiv:1811.00763) to its continuous instances; it is derived here and is not a statement
of the paper.
-/

namespace MathlibExt.GameTheory.MechanismDesign.EqualRevenueMass

/-- The pricing expression `p (1 - (p / (p + b)) P(p))`. For `p > 0` and `b ≥ 0`, it is the
expected receipt if the other buyers jointly refuse with probability `P(p)` and an independent
equal-revenue buyer refuses with probability `p / (p + b)`. -/
noncomputable def eqRevH (P : ℝ → ℝ) (b p : ℝ) : ℝ := p * (1 - p / (p + b) * P p)

variable {P : ℝ → ℝ}

theorem eqRevH_eq (P : ℝ → ℝ) (b p : ℝ) : eqRevH P b p = p - p ^ 2 * P p / (p + b) := by
  unfold eqRevH
  ring

/-- At a positive price `p`, if `P(p) ≤ 1`, increasing nonnegative mass `b` to `b'` increases
the pricing expression by at most `b' - b`. -/
theorem eqRevH_sub_le {b b' p : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') (hp : 0 < p) (hP1 : P p ≤ 1) :
    eqRevH P b' p - eqRevH P b p ≤ b' - b := by
  rw [eqRevH_eq, eqRevH_eq]
  have hA : 0 < p + b := by linarith
  have hB : 0 < p + b' := by linarith
  have hX : p ^ 2 * P p ≤ (p + b) * (p + b') := by
    have h1 : p ^ 2 * P p ≤ p ^ 2 * 1 := mul_le_mul_of_nonneg_left hP1 (sq_nonneg p)
    nlinarith [mul_nonneg hb (hb.trans hbb), mul_nonneg hp.le hb, mul_nonneg hp.le (hb.trans hbb)]
  have key : p ^ 2 * P p / (p + b) - p ^ 2 * P p / (p + b') ≤ b' - b := by
    rw [div_sub_div _ _ hA.ne' hB.ne', div_le_iff₀ (mul_pos hA hB)]
    have e : p ^ 2 * P p * (p + b') - (p + b) * (p ^ 2 * P p) = (b' - b) * (p ^ 2 * P p) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hX (by linarith)
  linarith

/-- A nonnegative mass is at most one if the pricing expression is at most one at every
price above one and `P(p) ≤ 1` at all those prices. -/
theorem le_one_of_feasible (hP : ∀ p, 1 < p → P p ≤ 1) {b : ℝ}
    (hfeas : ∀ p, 1 < p → eqRevH P b p ≤ 1) : b ≤ 1 := by
  by_contra h
  have hb1 : 0 < b - 1 := by linarith [not_le.1 h]
  set p := (b + 1) / (b - 1) with hp_def
  have hpb : p * (b - 1) = b + 1 := div_mul_cancel₀ _ hb1.ne'
  have hp1 : 1 < p := by
    rw [hp_def, lt_div_iff₀ hb1]
    linarith
  have hpos : 0 < p + b := by linarith
  have hle : p ^ 2 * P p / (p + b) ≤ p ^ 2 / (p + b) := by
    refine div_le_div_of_nonneg_right ?_ hpos.le
    calc p ^ 2 * P p ≤ p ^ 2 * 1 := mul_le_mul_of_nonneg_left (hP p hp1) (sq_nonneg p)
      _ = p ^ 2 := mul_one _
  have hlt : p ^ 2 / (p + b) < p - 1 := by
    rw [div_lt_iff₀ hpos]
    nlinarith [hpb]
  have hf := hfeas p hp1
  rw [eqRevH_eq] at hf
  linarith

/-- **Largest feasible equal-revenue mass.** Suppose `P(p) ≤ 1` for `p > 1` and at initial
mass `b₀ ≥ 0` the pricing expression is at most one there. There is a largest feasible mass
`b ∈ [b₀, 1]`. At this mass the supremum over prices above one is one, whether or not a
price attains it. Every larger mass exceeds the revenue bound at some price above one. -/
theorem exists_maximal_mass (hP : ∀ p, 1 < p → P p ≤ 1) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (h₀ : ∀ p, 1 < p → eqRevH P b₀ p ≤ 1) :
    ∃ b, b₀ ≤ b ∧ b ≤ 1 ∧ (∀ p, 1 < p → eqRevH P b p ≤ 1) ∧
      (∀ η, 0 < η → ∃ p, 1 < p ∧ 1 - η ≤ eqRevH P b p) ∧
      ∀ b', b < b' → ∃ p, 1 < p ∧ 1 < eqRevH P b' p := by
  set S : Set ℝ := {b | b₀ ≤ b ∧ ∀ p, 1 < p → eqRevH P b p ≤ 1} with hS
  have hne : S.Nonempty := ⟨b₀, le_rfl, h₀⟩
  have hbdd : BddAbove S := ⟨1, fun b hb => le_one_of_feasible hP hb.2⟩
  set bs := sSup S with hbs
  have hb₀bs : b₀ ≤ bs := le_csSup hbdd ⟨le_rfl, h₀⟩
  have hbs0 : 0 ≤ bs := hb₀.trans hb₀bs
  -- the supremum is feasible
  have hfeas : ∀ p, 1 < p → eqRevH P bs p ≤ 1 := by
    intro p hp
    by_contra hgt
    have hgt' : 1 < eqRevH P bs p := not_le.1 hgt
    obtain ⟨b, hbS, hlt⟩ := exists_lt_of_lt_csSup hne
      (show bs - (eqRevH P bs p - 1) < bs by linarith)
    have hd := eqRevH_sub_le (P := P) (hb₀.trans hbS.1) (le_csSup hbdd hbS) (by linarith)
      (hP p hp)
    linarith [hbS.2 p hp]
  -- every larger mass is infeasible
  have hmax : ∀ b', bs < b' → ∃ p, 1 < p ∧ 1 < eqRevH P b' p := by
    intro b' hb'
    by_contra hall
    have hS' : b' ∈ S := ⟨hb₀bs.trans hb'.le, fun p hp => not_lt.1 fun h => hall ⟨p, hp, h⟩⟩
    linarith [le_csSup hbdd hS']
  refine ⟨bs, hb₀bs, csSup_le hne fun b hb => le_one_of_feasible hP hb.2,
    hfeas, fun η hη => ?_, hmax⟩
  obtain ⟨p, hp, hgt⟩ := hmax (bs + η) (by linarith)
  have hd := eqRevH_sub_le (P := P) hbs0 (show bs ≤ bs + η by linarith) (by linarith) (hP p hp)
  exact ⟨p, hp, by linarith⟩

end MathlibExt.GameTheory.MechanismDesign.EqualRevenueMass
