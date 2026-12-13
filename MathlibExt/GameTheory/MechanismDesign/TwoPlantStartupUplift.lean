/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Uniform-price compensation for a two-plant procurement award -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoPlantStartupUplift

/-- **Expense of an idle or producing plant.** A plant may stay idle at no cost.
Producing $x>0$ incurs a unit startup expense and running expense $x²$. Both plants
have this same cost schedule and can accept any nonnegative output level.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
alternatives. The procurement and cost schedules are specified here. -/
def expense (x : ℝ) := if x=0 then 0 else 1 + x ^ 2

/-- **The change in the efficient number of suppliers is a strict local compensation peak.**
Deliver demand $q>0$ at least physical cost. At uniform price $p≥0$ compensate
each plant for the difference between its best profit and its awarded profit.
The optimal physical expense is the lesser of $1+q²$ and $2+q²/2$. The least
total compensation is $(q-1)²$ through $q=\sqrt2$, $(q-2)²/2$ from there to two,
and zero thereafter. On $1≤q≤2$ its unique highest value occurs at $\sqrt2$,
although each endpoint requires no compensation. One minimizing price is two
below demand two, and demand itself above it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
unilateral comparison. The physical cost and common-price shortfall are derived here. -/
theorem procurement :
    let rent := fun p : ℝ => max 0 (p ^ 2 / 4 - 1)
    let spend := fun q : ℝ => min (1 + q ^ 2) (2 + q ^ 2 / 2)
    let gap := fun q p => spend q + 2 * rent p - p * q
    let best := fun q : ℝ => if q≤Real.sqrt 2 then (q - 1) ^ 2 else (max 0 (2 - q)) ^ 2 / 2
    (∀ p≥0, IsGreatest {v | ∃ x : ℝ, 0≤x ∧ v=p * x - expense x} (rent p)) ∧
      (∀ q : ℝ, 0<q →
        IsLeast {c | ∃ x ∈ Set.Icc (0 : ℝ) q, c=expense x + expense (q - x)} (spend q) ∧
        IsLeast {c | ∃ p : ℝ, 0≤p ∧ c=gap q p} (best q) ∧ gap q (max 2 q)=best q) ∧
        ∀ q ∈ Set.Icc (1 : ℝ) 2, best q≤best (Real.sqrt 2) ∧
          (best q=best (Real.sqrt 2) ↔ q=Real.sqrt 2) := by
  intro rent spend gap best
  have root := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2); have nn := Real.sqrt_nonneg (2 : ℝ)
  have r₁ : 1<Real.sqrt 2 := by nlinarith only [root, nn, sq_nonneg (Real.sqrt 2 - 1)]
  have r₂ : Real.sqrt 2<2 := by nlinarith only [root, nn, sq_nonneg (Real.sqrt 2 - 2)]
  have bill q (qp : 0<q) :
      IsLeast {c | ∃ x ∈ Set.Icc (0 : ℝ) q, c=expense x + expense (q - x)} (spend q) := by
    constructor
    · rcases le_total (1 + q ^ 2) (2 + q ^ 2 / 2) with l|u
      · refine ⟨0,⟨le_rfl, qp.le⟩, ?_⟩; simp [spend, min_eq_left l, expense, qp.ne']
      · refine ⟨q / 2,⟨by linarith, by linarith⟩, ?_⟩; dsimp only [spend]; rw [min_eq_right u]
        simp only [expense, ite_eq_right (show q / 2≠0 by linarith),
          ite_eq_right (show q - q / 2≠0 by linarith)]; ring
    · rintro _ ⟨x, hx, rfl⟩; by_cases z : x=0
      · rw [z]; simp [expense, spend, qp.ne']
      by_cases t : q - x=0
      · have e : x=q := by linarith
        rw [e]; simp [expense, spend, qp.ne']
      · apply (min_le_right ..).trans; simp only [expense, ite_eq_right z, ite_eq_right t]
        nlinarith only [sq_nonneg (q - 2 * x)]
  have regions q (qp : 0<q) : gap q (max 2 q)=best q := by
    dsimp [gap, rent, spend, best]; by_cases s : q≤Real.sqrt 2
    · rw [ite_eq_left s, min_eq_left (by nlinarith only [root, mul_self_le_mul_self qp.le s]),
        max_eq_left (by linarith : q≤2)]; norm_num; ring
    · have h := le_of_not_ge s
      rw [ite_eq_right s, min_eq_right (by nlinarith only [root, mul_self_le_mul_self nn h])]
      rcases le_total q 2 with l|u
      · rw [max_eq_left l, max_eq_right (sub_nonneg.mpr l)]; norm_num; ring
      · rw [max_eq_right u, max_eq_left (sub_nonpos.mpr u), max_eq_right (show 0≤q ^ 2 / 4 - 1 by
          nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ)≤2) u])]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro p hp; constructor
    · by_cases small : p ^ 2 / 4≤1
      · exact ⟨0, le_rfl, by simp [rent, expense, max_eq_left (sub_nonpos.mpr small)]⟩
      · have pos : p / 2≠0 := by
          intro e; have pp : p=0 := by linarith
          rw [pp] at small; norm_num at small
        refine ⟨p / 2, by linarith, ?_⟩
        rw [show rent p=p ^ 2 / 4 - 1 from max_eq_right (by linarith)]
        rw [expense, ite_eq_right pos]; ring
    · rintro _ ⟨x, _, rfl⟩; by_cases e : x=0
      · rw [e]; simp [expense, rent]
      · exact le_trans (by rw [expense, ite_eq_right e]; nlinarith only [sq_nonneg (2 * x - p)])
          (le_max_right 0 (p ^ 2 / 4 - 1))
  · intro q hq; have hit := regions q hq
    refine ⟨bill q hq,⟨⟨max 2 q, (by positivity), hit.symm⟩, ?_⟩, hit⟩
    rintro _ ⟨p, hp, rfl⟩; rw [← hit]; dsimp [gap, rent]; rcases le_total q 2 with l|u
    · rw [max_eq_left l]; norm_num; rcases le_total p 2 with b|a
      · nlinarith only [mul_nonneg (sub_nonneg.mpr b) hq.le, le_max_left 0 (p ^ 2 / 4 - 1)]
      · nlinarith only [le_max_right 0 (p ^ 2 / 4 - 1), sq_nonneg (p - 2),
          mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr l)]
    · rw [max_eq_right u, max_eq_right (show 0≤q ^ 2 / 4 - 1 by
        nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ)≤2) u])]
      nlinarith only [le_max_right 0 (p ^ 2 / 4 - 1), sq_nonneg (p - q)]
  · intro q hq; dsimp [best]; rw [ite_eq_left le_rfl]; split_ifs with s
    · have mono := mul_self_le_mul_self (sub_nonneg.mpr hq.1) (sub_le_sub_right s 1)
      refine ⟨by nlinarith only [mono], ?_, ?_⟩
      · intro e; by_contra ne; nlinarith only [e, mul_pos (sub_pos.mpr (lt_of_le_of_ne s ne))
          (show 0<q + Real.sqrt 2 - 2 by linarith [hq.1])]
      · rintro rfl; rfl
    · rw [max_eq_right (sub_nonneg.mpr hq.2)]; have lt := lt_of_not_ge s
      have z := mul_pos (sub_pos.mpr lt) (show 0<4 - q - Real.sqrt 2 by linarith [hq.2])
      exact ⟨by nlinarith only [root, z],
        iff_of_false (by intro e; nlinarith only [e, root, z]) lt.ne'⟩

end MathlibExt.GameTheory.TwoPlantStartupUplift
