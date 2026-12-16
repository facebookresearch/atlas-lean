/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Integral.IntervalIntegral.AbelInequality

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Abel's inequality for integrals

* A jump at the left endpoint: `f = 0` at `0` and `f = 1` on `(0, 1]`, with `g = 1`. Here `f` is
  constant on `(0, 1]` but `f 0 ≠ f(0⁺)`; the right-limit form is an equality, the endpoint form is
  strict.
* A nonconstant weight with a jump, `f = 0` at `0` and `f x = x + 1` on `(0, 1]`, against the
  signed `g x = 2 x - 1/2` (negative near `0`) whose tail integrals `(1 - y) (y + 1/2)` are
  nonnegative: the right-limit form gives `1/2 ≤ 11/12`, the endpoint form only `0 ≤ 11/12`.
* The tail hypothesis cannot be dropped: for `f x = x` and `g x = 1 - 2 x` some tail is negative and
  `∫ f g = -1/6 < 0 = f(0⁺) ∫ g`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace MathlibExtTest.MeasureTheory.Integral.IntervalIntegral.AbelInequality

private theorem integral_of_deriv {F F' : ℝ → ℝ} {a b : ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hc : Continuous F') : ∫ x in a..b, F' x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hc.intervalIntegrable a b)

/-! ### A jump at the left endpoint -/

/-- `0` at nonpositive points, `1` at positive points. -/
private noncomputable def f₀ (x : ℝ) : ℝ := if x ≤ 0 then 0 else 1

private theorem f₀_pos {x : ℝ} (hx : 0 < x) : f₀ x = 1 := by
  simp only [f₀, not_le.2 hx, ↓reduceIte]

private theorem mono_f₀ : MonotoneOn f₀ (Icc 0 1) := fun x _ y _ hxy => by
  simp only [f₀]
  split_ifs <;> linarith

private theorem lim_f₀ : Tendsto f₀ (𝓝[>] 0) (𝓝 1) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (f₀_pos hx).symm)

private theorem integral_f₀ : ∫ x in (0 : ℝ)..1, f₀ x * 1 = 1 := by
  have h : ∫ x in (0 : ℝ)..1, f₀ x * 1 = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [f₀_pos hx.1, mul_one]
  rw [h]
  simp

/-- `f₀` is constant on `(0, 1]`, yet its value at `0` is not its right limit `1`. -/
example : (∀ x ∈ Ioc (0 : ℝ) 1, f₀ x = 1) ∧ f₀ 0 ≠ 1 :=
  ⟨fun x hx => f₀_pos hx.1, by simp [f₀]⟩

/-- **The right-limit form is sharp here**: `f(0⁺) ∫ g = 1 = ∫ f g`. -/
example : (1 : ℝ) * ∫ _ in (0 : ℝ)..1, (1 : ℝ) ≤ ∫ x in (0 : ℝ)..1, f₀ x * 1 :=
  le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_of_tendsto zero_lt_one mono_f₀ lim_f₀
    intervalIntegrable_const fun y hy => by
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      linarith [hy.2]

/-- **The endpoint form is strict here**: `f(0) ∫ g = 0 < 1 = ∫ f g`. -/
example : f₀ 0 * ∫ _ in (0 : ℝ)..1, (1 : ℝ) < ∫ x in (0 : ℝ)..1, f₀ x * 1 := by
  rw [integral_f₀]
  simp [f₀]

/-! ### A nonconstant weight with a jump, against a signed integrand -/

/-- `0` at nonpositive points, `x + 1` at positive points. -/
private noncomputable def f₁ (x : ℝ) : ℝ := if x ≤ 0 then 0 else x + 1

private theorem f₁_pos {x : ℝ} (hx : 0 < x) : f₁ x = x + 1 := by
  simp only [f₁, not_le.2 hx, ↓reduceIte]

private theorem mono_f₁ : MonotoneOn f₁ (Icc 0 1) := fun x _ y _ hxy => by
  simp only [f₁]
  split_ifs <;> linarith

private theorem lim_f₁ : Tendsto f₁ (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => x + 1) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun x : ℝ => x + 1 := continuous_id.add continuous_const
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (f₁_pos hx).symm

/-- The tail integrals of `g x = 2 x - 1/2`. -/
private theorem tail_g {y : ℝ} : ∫ x in y..1, (2 * x - 1 / 2) = (1 - y) * (y + 1 / 2) := by
  refine (integral_of_deriv (F := fun x => x * x - 1 / 2 * x) (fun x => ?_)
    (by fun_prop)).trans ?_
  · exact (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).sub
      ((hasDerivAt_id' x).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  · ring

private theorem integral_f₁ :
    ∫ x in (0 : ℝ)..1, f₁ x * (2 * x - 1 / 2) = 11 / 12 := by
  have h : ∫ x in (0 : ℝ)..1, f₁ x * (2 * x - 1 / 2) =
      ∫ x in (0 : ℝ)..1, (x + 1) * (2 * x - 1 / 2) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [f₁_pos hx.1]
  rw [h]
  refine (integral_of_deriv (F := fun x => 2 / 3 * (x * x * x) + 3 / 4 * (x * x) - 1 / 2 * x)
    (fun x => ?_) (by fun_prop)).trans ?_
  · exact (((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).mul (hasDerivAt_id' x)).const_mul
      (2 / 3 : ℝ)).add (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (3 / 4 : ℝ))).sub
        ((hasDerivAt_id' x).const_mul (1 / 2 : ℝ)) |>.congr_deriv (by
          simp only [Pi.mul_apply]
          ring)
  · norm_num

/-- `g` is negative near `0`, while all its tail integrals on `[0, 1]` are nonnegative. -/
example : (2 * 0 - 1 / 2 : ℝ) < 0 ∧ ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ x in y..1, (2 * x - 1 / 2) :=
  ⟨by norm_num, fun y hy => by
    rw [tail_g]
    exact mul_nonneg (by linarith [hy.2]) (by linarith [hy.1])⟩

/-- **Right-limit form** for the jumping nonconstant weight: `1 * (1/2) ≤ 11/12`. -/
example : (1 : ℝ) * (1 / 2) ≤ ∫ x in (0 : ℝ)..1, f₁ x * (2 * x - 1 / 2) := by
  have h := le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_of_tendsto zero_lt_one mono_f₁
    lim_f₁ ((by fun_prop : Continuous fun x : ℝ => 2 * x - 1 / 2).intervalIntegrable 0 1)
    fun y hy => by
      rw [tail_g]
      exact mul_nonneg (by linarith [hy.2]) (by linarith [hy.1])
  have h0 : ∫ x in (0 : ℝ)..1, (2 * x - 1 / 2) = 1 / 2 := by
    rw [tail_g]
    norm_num
  rwa [h0] at h

/-- The endpoint form gives only `f(0) ∫ g = 0`, well below the true value `11/12`. -/
example : f₁ 0 * ∫ x in (0 : ℝ)..1, (2 * x - 1 / 2) = 0 ∧
    ∫ x in (0 : ℝ)..1, f₁ x * (2 * x - 1 / 2) = 11 / 12 :=
  ⟨by simp [f₁], integral_f₁⟩

/-! ### The tail hypothesis cannot be dropped -/

/-- For `g x = 1 - 2 x` the tail on `[1/2, 1]` is negative. -/
example : ∫ x in (1 / 2 : ℝ)..1, (1 - 2 * x) = -1 / 4 := by
  refine (integral_of_deriv (F := fun x => x - x * x) (fun x => ?_) (by fun_prop)).trans ?_
  · exact ((hasDerivAt_id' x).sub ((hasDerivAt_id' x).mul (hasDerivAt_id' x))).congr_deriv
      (by ring)
  · norm_num

/-- With `f x = x` (so `f(0⁺) = 0`) the conclusion fails: `∫ f g = -1/6 < 0 = 0 * ∫ g`. -/
example : ∫ x in (0 : ℝ)..1, x * (1 - 2 * x) < 0 * ∫ x in (0 : ℝ)..1, (1 - 2 * x) := by
  have h : ∫ x in (0 : ℝ)..1, x * (1 - 2 * x) = -1 / 6 := by
    refine (integral_of_deriv (F := fun x => 1 / 2 * (x * x) - 2 / 3 * (x * x * x))
      (fun x => ?_) (by fun_prop)).trans ?_
    · exact ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (1 / 2 : ℝ)).sub
        ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).mul (hasDerivAt_id' x)).const_mul
          (2 / 3 : ℝ))).congr_deriv (by
            simp only [Pi.mul_apply]
            ring)
    · norm_num
  rw [zero_mul, h]
  norm_num

/-- The canonical right limit is one on the left-jump example, and the bound uses it without
requiring a limit as input. -/
example : Function.rightLim f₀ 0 = 1 ∧
    Function.rightLim f₀ 0 * (∫ _ in (0 : ℝ)..1, (1 : ℝ)) ≤ ∫ x in (0 : ℝ)..1, f₀ x * 1 := by
  refine ⟨rightLim_eq_of_tendsto lim_f₀, ?_⟩
  apply le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_rightLim zero_lt_one mono_f₀
    intervalIntegrable_const
  intro y hy
  simpa using sub_nonneg.mpr hy.2

/-! ### Axioms -/

/--
info: 'le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg

/--
info: 'le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_left

/--
info: 'le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_of_tendsto

/--
info: 'le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_rightLim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg_rightLim

end MathlibExtTest.MeasureTheory.Integral.IntervalIntegral.AbelInequality
