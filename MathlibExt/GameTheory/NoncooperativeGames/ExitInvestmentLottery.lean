/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Continuous mixing in an outside-option investment game -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ExitInvestmentLottery
open MeasureTheory

/-- **Net payoff from building an outside option before bargaining.** Each of two
identical parties chooses a nonnegative real investment. Spending $x^2/2$ guarantees
an outside option worth $x$. A joint agreement has value $3/2$; the parties split its
excess over the two outside options equally when positive, otherwise they take their
outside options. The other party's payoff uses the same formula with $x,y$ exchanged.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares a proposed
agreement with outside alternatives. The investment and splitting rules are defined here. -/
def payoff (x y : ℝ) := x - x ^ 2 / 2 + max 0 (3 / 2 - y - x) / 2

/-- **Mixing the pure equilibrium levels fails, but a uniform interval is an equilibrium.**
With the two identical parties, quadratic costs, outside options and divisible surplus
specified above, and nonnegative unbounded investment choices, there are exactly two
pure equilibria. Both choose one half or both choose one. For any probability strictly
between zero and one on the upper level, an interior investment strictly outperforms
both endpoints against that lottery. Yet against a uniform opponent on $[1/2,1]$ every
point of that closed interval gives the same maximal expected payoff, and every other
nonnegative investment does strictly worse. In particular independent uniform play is
a symmetric mixed equilibrium. No uniqueness among continuous equilibria is asserted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, gives participation
benchmarks. The pure profiles and the contrast between the two lotteries are proved here. -/
theorem investments :
    let best := fun x y : ℝ => 0≤x ∧ ∀ t≥0, payoff t y≤payoff x y
    let mix := fun p x : ℝ => (1 - p) * payoff x (1 / 2) + p * payoff x 1
    let uniform := fun x : ℝ => x - x ^ 2 / 2 + (∫ y in (1 / 2 : ℝ)..1, max 0 (3 / 2 - x - y))
    (∀ x y, (best x y ∧ best y x) ↔ (x=1 / 2 ∧ y=1 / 2) ∨ (x=1 ∧ y=1)) ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
        mix p (1 / 2)<mix p t ∧ mix p 1<mix p t) ∧
      ∀ x≥0, uniform x≤1 / 2 ∧ (uniform x=1 / 2 ↔ x ∈ Set.Icc (1 / 2 : ℝ) 1) := by
  intro best mix uniform
  have parts x y : payoff x y=
      max (1 / 2 - (x - 1) ^ 2 / 2) (7 / 8 - y / 2 - (x - 1 / 2) ^ 2 / 2) := by
    dsimp [payoff]
    rcases le_or_gt (3 / 2 - y - x) 0 with l|l
    · rw [max_eq_left l, max_eq_left (by linarith only [l])]; ring
    · rw [max_eq_right l.le, max_eq_right (by linarith only [l])]; ring
  have responses x y : best x y ↔ (x=1 / 2 ∧ y≤3 / 4) ∨ (x=1 ∧ 3 / 4≤y) := by
    have U t : payoff t y≤max (1 / 2) (7 / 8 - y / 2) := by
      rw [parts]; apply max_le_max <;> nlinarith only [sq_nonneg (t - 1), sq_nonneg (t - 1 / 2)]
    constructor
    · rintro ⟨_, win⟩; have l := win (1 / 2) (by norm_num); have r := win 1 zero_le_one
      rw [parts] at r l; have u : 1 / 2≤payoff x y := by linarith only [(le_max_left ..).trans r]
      have v : 7 / 8 - y / 2≤payoff x y := by linarith only [(le_max_right ..).trans l]
      rw [parts] at u v
      rcases le_total (7 / 8 - y / 2 - (x - 1 / 2) ^ 2 / 2) (1 / 2 - (x - 1) ^ 2 / 2) with a|a
      · rw [max_eq_left a] at u v; right; constructor
        · by_contra ne; nlinarith only [u, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
        · nlinarith only [v, sq_nonneg (x - 1)]
      · rw [max_eq_right a] at u v; left; constructor
        · by_contra ne; nlinarith only [v, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
        · nlinarith only [u, sq_nonneg (x - 1 / 2)]
    · rintro (⟨rfl, h⟩|⟨rfl, h⟩)
      · refine ⟨by norm_num, ?_⟩; intro t _; apply (U t).trans
        rw [parts, max_eq_right (by linarith : (1 / 2 : ℝ)≤7 / 8 - y / 2)]
        have z := le_max_right (1 / 2 - (1 / 2 - 1) ^ 2 / 2)
            (7 / 8 - y / 2 - (1 / 2 - 1 / 2) ^ 2 / 2)
        linarith only [z]
      · refine ⟨zero_le_one, ?_⟩; intro t _; apply (U t).trans
        rw [parts, max_eq_left (by linarith : 7 / 8 - y / 2≤1 / 2)]
        have z := le_max_left (1 / 2 - (1 - 1) ^ 2 / 2) (7 / 8 - y / 2 - (1 - 1 / 2) ^ 2 / 2)
        linarith only [z]
  refine ⟨?_, ?_, ?_⟩
  · intro x y; rw [responses, responses]; constructor
    · rintro ⟨(⟨rfl, a⟩|⟨rfl, a⟩), (⟨rfl, b⟩|⟨rfl, b⟩)⟩ <;> norm_num at *
    · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩) <;> norm_num
  · intro p hp; let t := (1 + p) / 2; have lo : 1 / 2<t := by dsimp [t]; linarith only [hp.1]
    have hi : t<1 := by dsimp [t]; linarith only [hp.2]
    have value x (a : (1 / 2 : ℝ)≤x) (b : x≤1) : mix p x=(1 - p) / 2 + t * x - x ^ 2 / 2 := by
      dsimp [mix, payoff]; rw [max_eq_right (by linarith : 0≤3 / 2 - 1 / 2 - x),
        max_eq_left (by linarith : 3 / 2 - 1 - x≤0)]; dsimp [t]; ring
    refine ⟨t,⟨lo, hi⟩, ?_, ?_⟩ <;> rw [value t lo.le hi.le]
    · rw [value _ le_rfl (by norm_num)]; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr lo.ne')]
    · rw [value _ (by norm_num) le_rfl]; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hi.ne)]
  · intro x _; let k := 3 / 2 - x
    have integral a b (ab : a≤b) (bk : b≤k) :
        (∫ y in a..b, max 0 (k - y))=k * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
      have e : (∫ y in a..b, max 0 (k - y))=∫ y in a..b, k - y := by
        apply intervalIntegral.integral_congr; intro y hy; rw [Set.uIcc_of_le ab] at hy
        exact max_eq_right (sub_nonneg.mpr (hy.2.trans bk))
      rw [e, intervalIntegral.integral_sub (f := fun _ : ℝ => k) (g := fun y : ℝ => y)
          (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
        intervalIntegral.integral_const, integral_id]; simp; ring
    have none a b (ab : a≤b) (ka : k≤a) : (∫ y in a..b, max 0 (k - y))=0 := by
      calc
        _ = ∫ y in a..b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr; intro y hy; rw [Set.uIcc_of_le ab] at hy
          exact max_eq_left (sub_nonpos.mpr (ka.trans hy.1))
        _ = 0 := by simp
    change x - x ^ 2 / 2 + (∫ y in (1 / 2 : ℝ)..1, max 0 (k - y))≤1 / 2 ∧ _
    change _ ∧ (x - x ^ 2 / 2 + (∫ y in (1 / 2 : ℝ)..1, max 0 (k - y))=1 / 2 ↔ _)
    rcases lt_or_ge x (1 / 2) with low|low
    · rw [integral _ _ (by norm_num) (by dsimp [k]; linarith)]; dsimp [k]
      have z := sq_pos_of_ne_zero (sub_ne_zero.mpr low.ne)
      exact ⟨by nlinarith only [z], iff_of_false (by nlinarith only [z]) (fun h => low.not_ge h.1)⟩
    · rcases le_or_gt x 1 with hi|hi
      · have kl : (1 / 2 : ℝ)≤k := by dsimp [k]; linarith
        have kh : k≤1 := by dsimp [k]; linarith
        have cont : Continuous (fun y : ℝ => max 0 (k - y)) := by fun_prop
        rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (1 / 2) k)
          (cont.intervalIntegrable k 1), integral _ _ kl le_rfl, none _ _ kh le_rfl]
        dsimp [k]
        refine ⟨by nlinarith, iff_of_true (by ring) ⟨low, hi⟩⟩
      · rw [none _ _ (by norm_num) (by dsimp [k]; linarith)]
        have z := sq_pos_of_ne_zero (sub_ne_zero.mpr hi.ne')
        exact ⟨by nlinarith only [z], iff_of_false (by nlinarith only [z]) (fun a => hi.not_ge a.2)⟩

end MathlibExt.GameTheory.ExitInvestmentLottery
