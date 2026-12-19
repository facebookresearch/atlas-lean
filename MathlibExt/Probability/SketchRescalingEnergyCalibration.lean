/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Energy concentration under two coordinate rescalings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed counters, p. 76. Vadhan uses sign counters for a frequency moment.
Calibration from rescaled energy-concentration readings is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SketchRescalingEnergyCalibration
open Finset

/-- **Concentration after increasing one coordinate's energy.** The baseline $H$ is
the sum of squared normalized energy shares. If the selected share is $x$, multiply
its energy by $1+t$ and renormalize all shares. The result is this concentration.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed counters, p. 76. Vadhan uses signed counters to estimate the second
frequency moment. The coordinate-rescaling diagnostic is defined here. -/
noncomputable def probe (H x t : ℝ) := (H+(2*t+t^2)*x^2)/(1+t*x)^2

/-- **Two positive boosts identify all nonnegative energies up to common scale.**
Give each of two finite energy tables positive total, and suppose the reference sum
of squared energies is strictly less than the squared total. Observe the unscaled
concentration and the two concentrations for each selected coordinate, at two known
distinct positive boosts. Equality of these observations is equivalent to a common
positive multiplier between tables. Coordinates of energy zero are allowed. The
baseline hypothesis excludes concentration one, for which every boost of a point
mass leaves concentration one regardless of its position.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed counters, p. 76. Vadhan studies the variance of squared sign counters.
Identification by two positive coordinate boosts is derived here. -/
theorem identify {I : Type*} [Fintype I] (p q : I → ℝ) (a b : ℝ) (boost : 0 < a ∧ a < b)
    (np : ∀ i, 0 ≤ p i) (nq : ∀ i, 0 ≤ q i) (sp : 0 < ∑ i, p i) (sq : 0 < ∑ i, q i)
    (diverse : (∑ i, (p i) ^ 2) < (∑ i, p i) ^ 2) :
    let H := fun f : I → ℝ ↦ (∑ i,(f i)^2)/(∑ i,f i)^2
    let share := fun (f : I → ℝ) i ↦ f i/(∑ j,f j)
    (H p=H q ∧ ∀ i,probe (H p) (share p i) a=probe (H q) (share q i) a ∧
      probe (H p) (share p i) b=probe (H q) (share q i) b) ↔
      ∃ c : ℝ,0<c ∧ ∀ i,q i=c*p i := by
  intro H share
  have unique (h x y : ℝ) (hh : h<1) (px : 0≤x) (py : 0≤y)
      (A : probe h x a=probe h y a) (B : probe h x b=probe h y b) : x=y := by
    by_contra ne
    let F := fun t : ℝ ↦ 2*(x+y-h)+t*((1-h)*(x+y)+4*x*y)+2*t^2*x*y
    have root t (pt : 0<t) (eq : probe h x t=probe h y t) : F t=0 := by
      dsimp only [probe] at eq
      have e := (div_eq_div_iff (by positivity) (by positivity)).mp eq
      apply mul_left_cancel₀ (mul_ne_zero pt.ne' (sub_ne_zero.mpr ne)); dsimp [F]
      linear_combination e
    have A₀ := root _ boost.1 A; have B₀ := root _ (boost.1.trans boost.2) B
    have s : 0<x+y := by rcases lt_or_gt_of_ne ne with h|h <;> linarith
    have xy := mul_nonneg px py
    have pos : 0 < (1-h)*(x+y)+4*x*y+2*(a+b)*x*y := by
      have t := mul_pos (sub_pos.mpr hh) s
      have k := mul_nonneg (add_nonneg boost.1.le (boost.1.trans boost.2).le) xy
      linarith only [t,xy,k]
    have fact := mul_pos (sub_pos.mpr boost.2) pos
    dsimp [F] at A₀ B₀; nlinarith only [fact,A₀,B₀]
  constructor
  · rintro ⟨eq,all⟩; refine ⟨(∑ i,q i)/(∑ i,p i),div_pos sq sp,?_⟩; intro i
    obtain ⟨x,y⟩ := all i; rw [← eq] at x y
    have k := unique (H p) _ _ ((div_lt_one (sq_pos_of_pos sp)).mpr diverse)
      (div_nonneg (np i) sp.le) (div_nonneg (nq i) sq.le) x y
    field_simp [sp.ne',sq.ne'] at k ⊢; linarith
  · rintro ⟨c,hc,eq⟩
    have mass : (∑ i,q i)=c*(∑ i,p i) := by simp only [eq,mul_sum]
    have energy : (∑ i,(q i)^2)=c^2*(∑ i,(p i)^2) := by simp only [eq,mul_pow,mul_sum]
    have same : H p=H q := by dsimp only [H]; rw [energy,mass]; field_simp
    refine ⟨same,?_⟩; intro i; have k : share p i=share q i := by
      dsimp only [share]; rw [eq i,mass]; field_simp
    rw [k,same]; exact ⟨rfl,rfl⟩

end MathlibExt.Probability.SketchRescalingEnergyCalibration
