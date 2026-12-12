/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Mutual exit fees with publicly observed outside offers -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PartnershipExitFees
open MeasureTheory

/-- **Expected gain from keeping a partnership below two exit thresholds.** A continuing
partnership produces one unit. After two independent uniform outside offers in $[0,1]$
are publicly realized, either partner can unilaterally dissolve the agreement. An exit
fee raises that partner's acceptance threshold above its original share. Retain the
partnership when both offers are below their thresholds $a,b$. Otherwise take both
alternatives. Transfers cancel from aggregate surplus. Relative to always dissolving,
the expected gain integrates the surplus difference $1-x-y$ over the retention rectangle.
Each threshold is restricted to at most one; this excludes redundant fees above the
largest possible offer. Boundary indifference has no effect on expectations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.1, pp. 210–211, concerns outside
alternatives to a deal. The public offers and retention rectangle are defined here. -/
def gain (a b : ℝ) := ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, (1 - x) - y

/-- **An uneven initial split can force the larger partner's optimal exit fee to zero.**
Label the partner with the larger initial share first, so $1/2≤s≤1$. Among nonnegative
fees giving thresholds $s≤a≤1$ and $1-s≤b≤1$, the unique optimal pair is
$A=\max(s,2/3)$ and $B=1-A/2$. Subtract the original shares to obtain the fees. If
$s≤2/3$, both optimal thresholds are $2/3$ and the gain over always dissolving is
$4/27$. For larger $s$, only the smaller partner pays a positive exit fee. At every
fixed first threshold $a$, moving $b$ away from $1-a/2$ costs exactly
$a(b-1+a/2)^2/2$ in expected surplus, even when that conditional optimum is infeasible.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.1, pp. 210–211, uses outside
alternatives in bargaining. The exit-fee thresholds and welfare loss are proved here. -/
theorem optimalFees (s : ℝ) (large : 1 / 2 ≤ s) (part : s ≤ 1) :
    let A := max s (2 / 3); let B := 1 - A / 2
    let ok := fun a b => a ∈ Set.Icc s 1 ∧ b ∈ Set.Icc (1 - s) 1
    ok A B ∧ (∀ a b, gain a (1 - a / 2) - gain a b=a * (b - 1 + a / 2) ^ 2 / 2) ∧
      (∀ a b, ok a b → gain a b ≤ gain A B ∧ (gain a b=gain A B ↔ a=A ∧ b=B)) ∧
      (s ≤ 2 / 3 → gain A B=4 / 27) ∧ (2 / 3 ≤ s → A - s=0 ∧ B - (1 - s)=s / 2) := by
  intro A B ok
  have area a b : gain a b=a * b * (1 - (a + b) / 2) := by
    have inner x : (∫ y in (0 : ℝ)..b, (1 - x) - y)=(1 - x) * b - b ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1 - x) (g := fun y : ℝ => y)
        (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
        intervalIntegral.integral_const, integral_id]; simp only [smul_eq_mul]; ring
    dsimp [gain]; simp_rw [inner,
      show ∀ x : ℝ, (1 - x) * b - b ^ 2 / 2=(b - b ^ 2 / 2) - b * x by intro x; ring]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => b - b ^ 2 / 2) (g := fun x : ℝ => b * x)
      (continuous_const.intervalIntegrable ..)
      ((continuous_const.mul continuous_id).intervalIntegrable ..),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]; ring
  let H := fun a : ℝ => gain a (1 - a / 2)
  have gap a b : H a - gain a b=a * (b - 1 + a / 2) ^ 2 / 2 := by dsimp [H]; rw [area, area]; ring
  have lo : s ≤ A := le_max_left ..; have base : 2 / 3 ≤ A := le_max_right ..
  have hi : A ≤ 1 := max_le part (by norm_num); have floor : 0 < s := by linarith
  have valid : ok A B := by refine ⟨⟨lo, hi⟩, ?_⟩; dsimp [B]; constructor <;> linarith
  have top a (ha : a ∈ Set.Icc s 1) : H a ≤ H A ∧ (H a=H A → a=A) := by
    rcases le_or_gt s (2 / 3) with h | h
    · have ae : A=2 / 3 := max_eq_right h
      have diff : H A - H a=(a - 2 / 3) ^ 2 * (1 / 3 - a / 8) := by
        dsimp [H]; rw [area, area, ae]; ring
      have pos : 0 < 1 / 3 - a / 8 := by linarith [ha.2]
      constructor
      · linarith only [diff, mul_nonneg (sq_nonneg (a - 2 / 3)) pos.le]
      · intro eq; rw [eq, sub_self, eq_comm] at diff
        have e := sq_eq_zero_iff.mp ((mul_eq_zero.mp diff).resolve_right pos.ne'); linarith
    · have ae : A=s := max_eq_left h.le
      have delta : H A - H a=(a - s) / 8 * ((3 * s - 2) * (2 - s) + (a - s) * (4 - 2 * s - a)) := by
        dsimp [H]; rw [area, area, ae]; ring
      by_cases same : a=s
      · rw [same, ae]; simp
      · have pos := sub_pos.mpr (lt_of_le_of_ne ha.1 (Ne.symm same))
        have good : 0 < (3 * s - 2) * (2 - s) + (a - s) * (4 - 2 * s - a) := by
          apply add_pos <;> apply mul_pos <;> linarith [ha.2]
        have strict : H a < H A := by
          linarith only [delta, mul_pos (div_pos pos (by norm_num : (0 : ℝ)<8)) good]
        exact ⟨strict.le, fun eq => (strict.ne eq).elim⟩
  refine ⟨valid, gap, ?_, ?_, ?_⟩
  · intro a b box; obtain ⟨u, v⟩ := top a box.1; have ga := gap a b
    have ap := floor.trans_le box.1.1
    have bound : gain a b ≤ H a := by
      nlinarith only [ga, mul_nonneg ap.le (sq_nonneg (b - 1 + a / 2))]
    change gain a b ≤ H A ∧ (gain a b=H A ↔ a=A ∧ b=B)
    refine ⟨bound.trans u,⟨?_, ?_⟩⟩
    · intro eq; have ae := v (le_antisymm u (eq ▸ bound)); refine ⟨ae, ?_⟩
      have zero : a * (b - 1 + a / 2) ^ 2=0 := by linarith only [ga, bound, u, eq]
      have e := sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left ap.ne'); dsimp [B]; linarith
    · rintro ⟨rfl, rfl⟩; rfl
  · intro h; dsimp [B, A]; rw [max_eq_right h, area]; norm_num
  · intro h; dsimp [B, A]; rw [max_eq_left h]; constructor <;> ring

end MathlibExt.GameTheory.PartnershipExitFees
