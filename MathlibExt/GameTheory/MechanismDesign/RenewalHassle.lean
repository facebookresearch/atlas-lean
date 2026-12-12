/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Inverting cancellation hazards under repeated renewal hassle -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RenewalHassle

/-- **Expected cost after an opportunity to cancel.** Each period brings a fresh public
hassle draw $s$ uniform on $[0,1]$. Paying $s$ ends the subscription. Continuing instead
costs $l≥0$ now and discounts the next period's ex ante cost $V$ by $0<d<1$. At a given
continuation threshold $r=l+dV$ the subscriber pays the smaller of $s$ and $r$. Either
action is permitted on a tie, which has zero probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, uses discounted continuation
payoffs. The renewal and cancellation-cost operator is defined here. -/
def pay (r : ℝ) := ∫ s in (0 : ℝ)..1, min s r

/-- **Stationary cancellation identifies renewal losses only below saturation.** Write
$K=1-d/2$ and $F(q)=(1-d)q+dq^2/2$. There is a unique nonnegative stationary threshold
$r=l+d\,E[\min(s,r)]$, and the associated churn probability is $q=\min(1,r)$. A given
interior rate $q$ implies exactly $l=F(q)$. Below $K$ this relation determines the rate
uniquely and strictly increasingly. A rate of one instead admits every $l≥K$, at which
the threshold is $l+d/2$. At zero loss the threshold and rate are both zero. Expected
stationary cost is $q-q^2/2$, including when cancellation is certain.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, discounts future returns.
The stationary threshold and the exact cancellation-rate inverse are proved here. -/
theorem churn (d : ℝ) (disc : d ∈ Set.Ioo 0 1) :
    let I := Set.Icc (0 : ℝ) 1; let F := fun q : ℝ => (1 - d) * q + d * q ^ 2 / 2
    StrictMonoOn F I ∧ ∀ l : ℝ, 0 ≤ l → ∃ r, 0 ≤ r ∧ r=l + d * pay r ∧
      (∀ x ≥ 0, x=l + d * pay x ↔ x=r) ∧
      (∀ q ∈ I, q=min 1 r ↔ (q < 1 ∧ F q=l) ∨ (q=1 ∧ 1 - d / 2 ≤ l)) ∧
      pay r=min 1 r - (min 1 r) ^ 2 / 2 ∧ (1 - d / 2 ≤ l → r=l + d / 2) := by
  intro I F
  have law x (hx : x ∈ I) : pay x=x - x ^ 2 / 2 := by
    have con : Continuous (fun s : ℝ => min s x) := continuous_id.min continuous_const
    dsimp [pay]; rw [← intervalIntegral.integral_add_adjacent_intervals
      (con.intervalIntegrable 0 x) (con.intervalIntegrable x 1)]
    rw [intervalIntegral.integral_congr (g := fun s : ℝ => s) ?_, integral_id,
      intervalIntegral.integral_congr (g := fun _ => x) ?_, intervalIntegral.integral_const]
    · simp only [smul_eq_mul]; ring
    · intro s hs; rw [Set.uIcc_of_le hx.2] at hs; exact min_eq_right hs.1
    · intro s hs; rw [Set.uIcc_of_le hx.1] at hs; exact min_eq_left hs.2
  have sat x (hx : 1 ≤ x) : pay x=1 / 2 := by
    dsimp [pay]; rw [intervalIntegral.integral_congr (g := fun s : ℝ => s) ?_, integral_id]
    · norm_num
    · intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs; exact min_eq_left (hs.2.trans hx)
  have mono : StrictMonoOn F I := by
    intro x hx y hy lt; dsimp [F]; nlinarith only [mul_pos (sub_pos.mpr disc.2) (sub_pos.mpr lt),
      mul_nonneg disc.1.le (sub_nonneg.mpr ((sq_le_sq₀ hx.1 hy.1).2 lt.le))]
  have z : F 0=0 := by dsimp [F]; ring
  have h : F 1=1 - d / 2 := by dsimp [F]; ring
  have zero : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩; have one : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  refine ⟨mono, ?_⟩; intro l nl
  have classify x (nx : 0 ≤ x) : x=l + d * pay x ↔ (x < 1 ∧ F x=l) ∨ (1 ≤ x ∧ x=l + d / 2) := by
    rcases lt_or_ge x 1 with low|high
    · rw [law x ⟨nx, low.le⟩]; dsimp [F]; constructor <;> intro eq <;> grind
    · rw [sat x high]; constructor <;> intro eq <;> grind
  have existsR : ∃ r, 0 ≤ r ∧ r=l + d * pay r := by
    by_cases before : l < 1 - d / 2
    · have con : Continuous F := by dsimp [F]; fun_prop
      obtain ⟨q, hq, eq⟩ := intermediate_value_Icc zero_le_one con.continuousOn
        (show l ∈ Set.Icc (F 0) (F 1) by rw [z, h]; exact ⟨nl, before.le⟩)
      have low : q < 1 := by
        by_contra! no; have u := le_antisymm hq.2 no; rw [u, h] at eq; linarith
      exact ⟨q, hq.1, (classify q hq.1).2 (Or.inl ⟨low, eq⟩)⟩
    · have top : 1 ≤ l + d / 2 := by linarith
      exact ⟨_, zero_le_one.trans top, (classify _ (zero_le_one.trans top)).2 (Or.inr ⟨top, rfl⟩)⟩
  obtain ⟨r, nr, hr⟩ := existsR
  have inv x (nx : 0 ≤ x) (fixed : x=l + d * pay x) :
      (x < 1 ∧ F x=l ∧ l < 1 - d / 2) ∨ (1 ≤ x ∧ x=l + d / 2 ∧ 1 - d / 2 ≤ l) := by
    rcases (classify x nx).1 fixed with ⟨lt, eq⟩|⟨hi, eq⟩
    · exact Or.inl ⟨lt, eq, by have z := mono ⟨nx, lt.le⟩ one lt; rwa [eq, h] at z⟩
    · exact Or.inr ⟨hi, eq, by linarith⟩
  have res := inv r nr hr
  refine ⟨r, nr, hr, ?_, ?_, ?_, ?_⟩
  · intro x nx; constructor
    · intro eq; rcases inv x nx eq with ⟨lt, e, u⟩|⟨ge, e, u⟩ <;>
        rcases res with ⟨lt', e', u'⟩|⟨ge', e', u'⟩
      · exact mono.injOn ⟨nx, lt.le⟩ ⟨nr, lt'.le⟩ (e.trans e'.symm)
      all_goals linarith
    · rintro rfl; exact hr
  · intro q hq; rcases res with ⟨lt, e, u⟩|⟨ge, e, u⟩
    · rw [min_eq_right lt.le]; constructor
      · rintro rfl; exact Or.inl ⟨lt, e⟩
      · rintro (⟨_, x⟩|⟨_, x⟩)
        · exact mono.injOn hq ⟨nr, lt.le⟩ (x.trans e.symm)
        · linarith
    · rw [min_eq_left ge]; constructor
      · rintro rfl; exact Or.inr ⟨rfl, u⟩
      · rintro (⟨lt, x⟩|⟨x, _⟩)
        · have bad := mono hq one lt; rw [x, h] at bad; linarith
        · exact x
  · rcases le_or_gt r 1 with l|g
    · rw [min_eq_right l]; exact law _ ⟨nr, l⟩
    · rw [min_eq_left g.le, sat r g.le]; ring
  · rcases res with ⟨_, _, bad⟩|⟨_, e, _⟩ <;> grind

end MathlibExt.GameTheory.RenewalHassle
