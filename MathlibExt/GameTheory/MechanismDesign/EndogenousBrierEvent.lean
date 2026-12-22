/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Scoring an event that the forecaster can influence -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EndogenousBrierEvent

/-- **Expected loss for choosing the event chance and its forecast.** A binary event
would occur with probability $b$ without intervention. The forecaster may instead choose
probability $p$ at expense $k(p-b)^2/2$ and report $q$. It pays squared forecast error
on the realized binary outcome as well as the intervention expense. Both $p$ and $q$ lie
in $[0,1]$. No outcome-dependent constants are removed from the score.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 293, averages scores at a fixed
binary law. The intervention and reporting loss is defined here. -/
def loss (b k p q : ℝ) := p * (1 - q) ^ 2 + (1 - p) * q ^ 2 + k * (p - b) ^ 2 / 2

/-- **Truth about an endogenously chosen event need not mean leaving it alone.** Assume
$0≤b≤1$ and $k>0$. For a fixed final chance $p$, the unique best report is $p$ and the
excess loss from another report is $(q-p)^2$. If $k>2$, the unique best final chance
is $(kb-1)/(k-2)$ clipped to $[0,1]$. If $k<2$, only the endpoint nearest $b$ is
optimal, with both endpoints and no intermediate chance when $b=1/2$. At $k=2$ the
same endpoint rule holds except that every chance is optimal for $b=1/2$. In all cases
the report matches the final chance, not necessarily the initial one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 293, concerns eliciting a report
under a fixed law. The joint event and report optimizer is proved here. -/
theorem choice (b k : ℝ) (base : b ∈ Set.Icc 0 1) (cost : 0 < k) :
    let I := Set.Icc (0 : ℝ) 1
    let best := fun p q => p ∈ I ∧ q ∈ I ∧ ∀ x ∈ I,∀ y ∈ I, loss b k p q ≤ loss b k x y
    let M := max 0 (min 1 ((k * b - 1) / (k - 2)))
    (∀ p q, loss b k p q - loss b k p p=(q - p) ^ 2) ∧ (∀ p q, best p q ↔ q=p ∧ p ∈ I ∧
      (if 2 < k then p=M else
        (p=0 ∧ b ≤ 1 / 2) ∨ (p=1 ∧ 1 / 2 ≤ b) ∨ (k=2 ∧ b=1 / 2))) ∧
      (b ∈ I ∧ (∀ q ∈ I, loss b k b b ≤ loss b k b q) ∧ loss b k b b=b * (1 - b)) := by
  intro I best M
  let F := fun p => loss b k p p
  have report p q : loss b k p q - F p=(q - p) ^ 2 := by dsimp [F, loss]; ring
  have form p q : best p q ↔ q=p ∧ p ∈ I ∧ ∀ x ∈ I, F p ≤ F x := by
    constructor
    · rintro ⟨hp, _, h⟩; have same : q=p := by
        by_contra ne
        linarith only [h p hp p hp, report p q, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      exact ⟨same, hp, fun x hx => same ▸ h x hx x hx⟩
    · rintro ⟨rfl, hp, h⟩
      exact ⟨hp, hp, fun x hx y _ => by linarith only [h x hx, report x y, sq_nonneg (y - x)]⟩
  refine ⟨report, ?_,⟨base, fun q _ => by linarith only [report b q, sq_nonneg (q - b)],
    by dsimp [loss]; ring⟩⟩
  intro p q; rw [form]; apply and_congr_right; intro _; apply and_congr_right; intro hp
  by_cases high : 2 < k
  · rw [ite_eq_left high]; let v := (k * b - 1) / (k - 2); have kz := sub_pos.mpr high
    have eq : v * (k - 2)=k * b - 1 := div_mul_cancel₀ _ kz.ne'
    have mm : M ∈ I := ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
    have normal x (hx : x ∈ I) : 0 ≤ (M - v) * (x - M) := by
      change 0 ≤ (max 0 (min 1 v) - v) * (x - max 0 (min 1 v))
      rcases le_or_gt v 0 with z|z
      · rw [min_eq_right (by linarith), max_eq_left z]
        exact mul_nonneg (by linarith) (by linarith [hx.1])
      · rcases le_or_gt v 1 with y|y
        · rw [min_eq_right y, max_eq_right z.le]; simp
        · rw [min_eq_left y.le, max_eq_right zero_le_one]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hx.2])
    have diff x : F x - F M=(k - 2) * ((x - M) ^ 2 / 2 + (M - v) * (x - M)) := by
      dsimp [F, loss]; linear_combination (x - M) * eq
    constructor
    · intro h; by_contra ne; have sp := mul_pos kz (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
      nlinarith only [h M mm, sp, diff p, mul_nonneg kz.le (normal p hp)]
    · rintro rfl x hx
      nlinarith only [diff x, mul_nonneg kz.le (normal x hx), mul_nonneg kz.le (sq_nonneg (x - M))]
  · rw [ite_eq_right high]
    have e x : F x=(1 - x) * F 0 + x * F 1 + (2 - k) * x * (1 - x) / 2 := by
      dsimp [F, loss]; ring
    have ends : F 1 - F 0=k * (1 / 2 - b) := by dsimp [F, loss]; ring
    have n x (hx : x ∈ I) : 0 ≤ (2 - k) * x * (1 - x) :=
      mul_nonneg (mul_nonneg (by linarith) hx.1) (sub_nonneg.mpr hx.2)
    have d0 : F 0 ≤ F 1 ↔ b ≤ 1 / 2 := by
      rw [← sub_nonneg, ends, mul_nonneg_iff_of_pos_left cost, sub_nonneg]
    have d1 : F 1 ≤ F 0 ↔ 1 / 2 ≤ b := by
      rw [← sub_nonpos, ends]; constructor
      · intro z; by_contra! l; linarith only [z, mul_pos cost (sub_pos.mpr l)]
      · intro z; exact mul_nonpos_of_nonneg_of_nonpos cost.le (sub_nonpos.mpr z)
    have lower x (hx : x ∈ I) : min (F 0) (F 1) ≤ F x := by
      have l := le_min_iff.mp (le_rfl : min (F 0) (F 1) ≤ _)
      nlinarith only [e x, n x hx, mul_nonneg hx.1 (sub_nonneg.mpr l.2),
        mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr l.1)]
    constructor
    · intro h; have z := h 0 ⟨le_rfl, zero_le_one⟩; have o := h 1 ⟨zero_le_one, le_rfl⟩
      rcases eq_or_lt_of_le hp.1 with at0|p0
      · rw [← at0] at o; exact Or.inl ⟨at0.symm, d0.1 o⟩
      rcases eq_or_lt_of_le hp.2 with at1|p1
      · rw [at1] at z; exact Or.inr (Or.inl ⟨at1, d1.1 z⟩)
      have tie : F 1=F 0 := by
        rcases lt_trichotomy (F 1) (F 0) with less|eqv|more
        · nlinarith only [e p, n p hp, o, mul_pos (sub_pos.mpr p1) (sub_pos.mpr less)]
        · exact eqv
        · nlinarith only [e p, n p hp, z, mul_pos p0 (sub_pos.mpr more)]
      have bhalf := le_antisymm (d0.1 tie.ge) (d1.1 tie.le)
      right; right; refine ⟨?_, bhalf⟩; by_contra ne; have hlt : k < 2 := by grind
      rw [tie] at o; have ep := e p; rw [tie] at ep
      nlinarith only [ep, o, mul_pos (mul_pos (sub_pos.mpr hlt) p0) (sub_pos.mpr p1)]
    · rintro (⟨rfl, l⟩|⟨rfl, l⟩|⟨two, half⟩) x hx
      · exact (min_eq_left (d0.2 l)) ▸ lower x hx
      · exact (min_eq_right (d1.2 l)) ▸ lower x hx
      · have ep := e p; have ex := e x; have equal := le_antisymm (d0.2 half.le) (d1.2 half.ge)
        rw [two, equal] at ep ex; linarith only [ep, ex]

end MathlibExt.GameTheory.EndogenousBrierEvent
