/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Butler–Volmer electrode kinetics

At fixed surface composition, `η = E - E_eq` is the overpotential and oxidation counts positively.
The physical law has exchange current density `j₀ > 0`, transfer coefficients `αₐ > 0` and
`α_c > 0`, and an integer electron number `n ≥ 1`. At absolute temperature `T > 0`, the factor
`f = F / (R T)` is positive (`f > 0`). The phenomenological law does not assume `αₐ + α_c = 1`.
The definitions extend the current formulas algebraically to all real parameters; each theorem
states the hypotheses needed for its conclusion.

## References

- M. Z. Bazant, *Theory of Chemical Kinetics and Charge Transfer Based on Nonequilibrium
  Thermodynamics*, Accounts of Chemical Research 46 (2013), 1144–1160.
  [arXiv:1208.1587v5](https://arxiv.org/abs/1208.1587v5), Eq. (27), counts reduction positively.
- E. R. Cohen et al., *Quantities, Units and Symbols in Physical Chemistry* (IUPAC Green Book),
  3rd ed. (2007), [§2.13, p. 72](https://doi.org/10.1039/9781847557889).
- M. Z. Bazant, *10.626 Electrochemical Energy Systems*, lecture notes (2011), Lecture 13,
  Butler–Volmer equation, Sec. 3C, p. 4
  ([PDF](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec13.pdf)):
  the symmetric case as a hyperbolic sine and its inversion by the inverse hyperbolic sine.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.ButlerVolmer

open Filter Topology

/-- Algebraic extension of the anodic partial current density: for arbitrary real parameters,
its value is `j₀ * exp (αₐ * n * f * η)`. -/
noncomputable def anodicCurrentDensity (j₀ αₐ n f η : ℝ) : ℝ :=
  j₀ * Real.exp (αₐ * n * f * η)

/-- Algebraic extension of the signed cathodic partial current density: for arbitrary real
parameters, its value is `-(j₀ * exp (-(α_c * n * f * η)))`. -/
noncomputable def cathodicCurrentDensity (j₀ α_c n f η : ℝ) : ℝ :=
  -(j₀ * Real.exp (-(α_c * n * f * η)))

/-- Algebraic extension of the oxidation-positive Butler–Volmer net current density: for arbitrary
real parameters, its value is `j₀ * (exp (αₐ * n * f * η) - exp (-(α_c * n * f * η)))`. -/
noncomputable def netCurrentDensity (j₀ αₐ α_c n f η : ℝ) : ℝ :=
  j₀ * (Real.exp (αₐ * n * f * η) - Real.exp (-(α_c * n * f * η)))

/-- For arbitrary real parameters, the net current density is the sum of the anodic and signed
cathodic partial current densities at the same overpotential `η`. -/
theorem netCurrentDensity_eq_add (j₀ αₐ α_c n f η : ℝ) :
    netCurrentDensity j₀ αₐ α_c n f η =
      anodicCurrentDensity j₀ αₐ n f η + cathodicCurrentDensity j₀ α_c n f η := by
  rw [netCurrentDensity, anodicCurrentDensity, cathodicCurrentDensity, mul_sub, sub_eq_add_neg]

/-- With `η = 0` and all other parameters arbitrary real numbers, the anodic current is `j₀`. -/
@[simp] theorem anodicCurrentDensity_zero (j₀ αₐ n f : ℝ) :
    anodicCurrentDensity j₀ αₐ n f 0 = j₀ := by
  simp [anodicCurrentDensity]

/-- With `η = 0` and all other parameters arbitrary real numbers, the cathodic current is `-j₀`. -/
@[simp] theorem cathodicCurrentDensity_zero (j₀ α_c n f : ℝ) :
    cathodicCurrentDensity j₀ α_c n f 0 = -j₀ := by
  simp [cathodicCurrentDensity]

/-- If `0 ≤ j₀`, then at `η = 0` the magnitude of the cathodic current is `j₀`, for all real
`α_c`, `n` and `f`. -/
theorem abs_cathodicCurrentDensity_zero {j₀ : ℝ} (hj : 0 ≤ j₀) (α_c n f : ℝ) :
    |cathodicCurrentDensity j₀ α_c n f 0| = j₀ := by
  simp [abs_of_nonneg hj]

/-- With `η = 0` and all other parameters arbitrary real numbers, the net current is zero. -/
@[simp] theorem netCurrentDensity_zero (j₀ αₐ α_c n f : ℝ) :
    netCurrentDensity j₀ αₐ α_c n f 0 = 0 := by
  simp [netCurrentDensity]

/-- For arbitrary real parameters the derivative of the net current at `η` is
`j₀ * n * f * (αₐ * exp (αₐ * n * f * η) + α_c * exp (-(α_c * n * f * η)))`. -/
theorem hasDerivAt_netCurrentDensity (j₀ αₐ α_c n f η : ℝ) :
    HasDerivAt (netCurrentDensity j₀ αₐ α_c n f)
      (j₀ * n * f * (αₐ * Real.exp (αₐ * n * f * η) + α_c * Real.exp (-(α_c * n * f * η)))) η := by
  have ha := ((hasDerivAt_id' η).const_mul (αₐ * n * f)).exp
  have hc := ((hasDerivAt_id' η).const_mul (α_c * n * f)).neg.exp
  apply ((ha.sub hc).const_mul j₀).congr_deriv
  simp only [Pi.neg_apply, mul_one]
  ring

/-- For arbitrary real parameters, the slope of the linearization at `η = 0` is
`j₀ * (αₐ + α_c) * n * f`. -/
theorem deriv_netCurrentDensity_zero (j₀ αₐ α_c n f : ℝ) :
    deriv (netCurrentDensity j₀ αₐ α_c n f) 0 = j₀ * (αₐ + α_c) * n * f := by
  rw [(hasDerivAt_netCurrentDensity j₀ αₐ α_c n f 0).deriv]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  ring

/-- If `0 < j₀`, `0 < αₐ`, `0 < α_c`, `0 < n` and `0 < f`, a real charge-transfer resistance
`R_ct` times the equilibrium current slope equals `1` if and only if
`R_ct = 1 / (j₀ * (αₐ + α_c) * n * f)`. -/
theorem chargeTransferResistance_iff {j₀ αₐ α_c n f : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) (R_ct : ℝ) :
    R_ct * deriv (netCurrentDensity j₀ αₐ α_c n f) 0 = 1 ↔
      R_ct = 1 / (j₀ * (αₐ + α_c) * n * f) := by
  have hs := mul_pos (mul_pos (mul_pos hj (add_pos ha hc)) hn) hf
  rw [deriv_netCurrentDensity_zero, eq_div_iff hs.ne']

/-- If `0 < j₀`, `0 < αₐ`, `0 < α_c`, `0 < n` and `0 < f`, the net current is strictly
increasing as a function of `η` on the whole real line. -/
theorem strictMono_netCurrentDensity {j₀ αₐ α_c n f : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) : StrictMono (netCurrentDensity j₀ αₐ α_c n f) := by
  intro x y hxy
  apply mul_lt_mul_of_pos_left _ hj
  apply sub_lt_sub
  · exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy (mul_pos (mul_pos ha hn) hf))
  · exact Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hxy (mul_pos (mul_pos hc hn) hf)))

/-- If `0 < j₀`, `0 < αₐ`, `0 < α_c`, `0 < n` and `0 < f`, the net current at `η` is positive
if and only if `0 < η`. -/
theorem netCurrentDensity_pos_iff {j₀ αₐ α_c n f η : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) :
    0 < netCurrentDensity j₀ αₐ α_c n f η ↔ 0 < η := by
  simpa only [netCurrentDensity_zero] using
    (strictMono_netCurrentDensity hj ha hc hn hf).lt_iff_lt (a := 0) (b := η)

/-- If `0 < j₀`, `0 < αₐ`, `0 < α_c`, `0 < n` and `0 < f`, the net current at `η` is negative
if and only if `η < 0`. -/
theorem netCurrentDensity_neg_iff {j₀ αₐ α_c n f η : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) :
    netCurrentDensity j₀ αₐ α_c n f η < 0 ↔ η < 0 := by
  simpa only [netCurrentDensity_zero] using
    (strictMono_netCurrentDensity hj ha hc hn hf).lt_iff_lt (a := η) (b := 0)

/-- If `0 < j₀`, `0 < αₐ`, `0 < α_c`, `0 < n` and `0 < f`, the net current at `η` is zero
if and only if `η = 0`. -/
theorem netCurrentDensity_eq_zero_iff {j₀ αₐ α_c n f η : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) :
    netCurrentDensity j₀ αₐ α_c n f η = 0 ↔ η = 0 := by
  simpa only [netCurrentDensity_zero] using
    (strictMono_netCurrentDensity hj ha hc hn hf).injective.eq_iff (a := η) (b := 0)

/-- If `0 < j₀`, the anodic current divided by the cathodic current magnitude is
`exp ((αₐ + α_c) * n * f * η)` for all real `αₐ`, `α_c`, `n`, `f` and `η`. -/
theorem anodic_div_abs_cathodic {j₀ : ℝ} (hj : 0 < j₀) (αₐ α_c n f η : ℝ) :
    anodicCurrentDensity j₀ αₐ n f η / |cathodicCurrentDensity j₀ α_c n f η| =
      Real.exp ((αₐ + α_c) * n * f * η) := by
  rw [anodicCurrentDensity, cathodicCurrentDensity, abs_neg,
    abs_of_pos (mul_pos hj (Real.exp_pos _)), mul_div_mul_left _ _ hj.ne', ← Real.exp_sub]
  congr 1
  ring

/-- If `0 < j₀`, `0 < n` and `0 < f`, the anodic-to-cathodic magnitude ratio equals
`exp (n * f * η)` for every real `η` if and only if `αₐ + α_c = 1`. Neither coefficient is
assumed positive for this characterization. -/
theorem partialCurrentRatio_eq_exp_iff {j₀ n f : ℝ} (hj : 0 < j₀) (hn : 0 < n) (hf : 0 < f)
    (αₐ α_c : ℝ) :
    (∀ η : ℝ, anodicCurrentDensity j₀ αₐ n f η / |cathodicCurrentDensity j₀ α_c n f η| =
      Real.exp (n * f * η)) ↔ αₐ + α_c = 1 := by
  simp only [anodic_div_abs_cathodic hj]
  constructor
  · intro h
    have h₁ := Real.exp_injective (h 1)
    simp only [mul_one] at h₁
    exact mul_right_cancel₀ hn.ne' (by simpa only [one_mul] using mul_right_cancel₀ hf.ne' h₁)
  · intro h η
    rw [h, one_mul]

/-- If `0 < α` and `α < 1`, the single-step coefficients `αₐ = 1 - α` and `α_c = α` satisfy
`(1 - α) + α = 1`, `0 < 1 - α` and `0 < α`. -/
theorem complementary_coefficients {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) :
    (1 - α) + α = 1 ∧ 0 < 1 - α ∧ 0 < α :=
  ⟨sub_add_cancel _ _, sub_pos.mpr h₁, h₀⟩

/-- For arbitrary real `j₀`, `α`, `n`, `f`, `η` and equal transfer coefficients `αₐ = α_c = α`,
the net current is `2 * j₀ * sinh (α * n * f * η)`. -/
theorem netCurrentDensity_symmetric (j₀ α n f η : ℝ) :
    netCurrentDensity j₀ α α n f η = 2 * j₀ * Real.sinh (α * n * f * η) := by
  rw [netCurrentDensity, Real.sinh_eq]
  ring

/-- For arbitrary real `j₀`, `α`, `n`, `f`, `η` and equal transfer coefficients `αₐ = α_c = α`,
the net current at `-η` is the negative of the net current at `η`. -/
theorem netCurrentDensity_symmetric_neg (j₀ α n f η : ℝ) :
    netCurrentDensity j₀ α α n f (-η) = -netCurrentDensity j₀ α α n f η := by
  simp only [netCurrentDensity_symmetric, mul_neg, Real.sinh_neg]

/-- Algebraic extension of Bazant's reduction-positive current per active site
(arXiv:1208.1587v5, Eq. (27)): for arbitrary real parameters, its value is
`I₀ * (exp (-(α_c * n * f * η)) - exp (αₐ * n * f * η))`. -/
noncomputable def reductionCurrent (I₀ αₐ α_c n f η : ℝ) : ℝ :=
  I₀ * (Real.exp (-(α_c * n * f * η)) - Real.exp (αₐ * n * f * η))

/-- If the site density satisfies `0 < σ`, then for `j₀ = σ * I₀` the oxidation-positive net
current density is `-σ * I`, where `I` is the reduction current per site. In particular the net
current density is positive if and only if `I < 0`. The remaining real parameters are arbitrary. -/
theorem bazant_sign_conversion {σ : ℝ} (hσ : 0 < σ) (I₀ αₐ α_c n f η : ℝ) :
    netCurrentDensity (σ * I₀) αₐ α_c n f η = -σ * reductionCurrent I₀ αₐ α_c n f η ∧
      (0 < netCurrentDensity (σ * I₀) αₐ α_c n f η ↔ reductionCurrent I₀ αₐ α_c n f η < 0) := by
  have h : netCurrentDensity (σ * I₀) αₐ α_c n f η = -σ * reductionCurrent I₀ αₐ α_c n f η := by
    unfold netCurrentDensity reductionCurrent
    ring
  refine ⟨h, ?_⟩
  rw [h, neg_mul, neg_pos]
  simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ hσ (b := reductionCurrent I₀ αₐ α_c n f η) (c := 0))

-- For `j₀ > 0`, dividing by the anodic current gives `1 - exp (-((αₐ + α_c) * n * f * η))`.
private theorem net_div_anodic {j₀ : ℝ} (hj : 0 < j₀) (αₐ α_c n f η : ℝ) :
    netCurrentDensity j₀ αₐ α_c n f η / anodicCurrentDensity j₀ αₐ n f η =
      1 - Real.exp (-((αₐ + α_c) * n * f * η)) := by
  rw [netCurrentDensity, anodicCurrentDensity, mul_div_mul_left _ _ hj.ne', sub_div,
    div_self (Real.exp_ne_zero _), ← Real.exp_sub]
  congr 2
  ring

/-- If `0 < j₀`, `0 < αₐ`, `0 < α_c`, `0 < n` and `0 < f`, the ratio of net to anodic
current density tends to `1` as `η → +∞`. -/
theorem tendsto_net_div_anodic_atTop {j₀ αₐ α_c n f : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) :
    Tendsto (fun η ↦ netCurrentDensity j₀ αₐ α_c n f η / anodicCurrentDensity j₀ αₐ n f η)
      atTop (𝓝 1) := by
  have hlin : Tendsto (fun η : ℝ ↦ (αₐ + α_c) * n * f * η) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos (mul_pos (add_pos ha hc) hn) hf)
  have hdecay := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  simpa only [net_div_anodic hj, Function.comp_apply, sub_zero] using hdecay.const_sub 1

/-- If `0 < j₀`, `0 < αₐ`, `0 < α_c`, `0 < n` and `0 < f`, the difference between the
logarithm of the net current and the anodic Tafel line `log j₀ + αₐ * n * f * η` tends to `0`
as `η → +∞`. -/
theorem tendsto_log_net_sub_tafel_atTop {j₀ αₐ α_c n f : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) :
    Tendsto (fun η ↦ Real.log (netCurrentDensity j₀ αₐ α_c n f η) -
      (Real.log j₀ + αₐ * n * f * η)) atTop (𝓝 0) := by
  have hlog := (tendsto_net_div_anodic_atTop hj ha hc hn hf).log one_ne_zero
  rw [Real.log_one] at hlog
  apply hlog.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
  have hnet := (netCurrentDensity_pos_iff hj ha hc hn hf).2 hη
  rw [anodicCurrentDensity, Real.log_div hnet.ne' (mul_pos hj (Real.exp_pos _)).ne',
    Real.log_mul hj.ne' (Real.exp_ne_zero _), Real.log_exp]

open scoped ContDiff

/-- For arbitrary real parameters, the net current density is an infinitely differentiable
function of the overpotential `η`. -/
theorem contDiff_netCurrentDensity (j₀ αₐ α_c n f : ℝ) :
    ContDiff ℝ ∞ (netCurrentDensity j₀ αₐ α_c n f) := by
  unfold netCurrentDensity
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).exp.sub
    (contDiff_const.mul contDiff_id).neg.exp)

/-- For arbitrary real parameters, the net current density is a continuous function of the
overpotential `η`. -/
theorem continuous_netCurrentDensity (j₀ αₐ α_c n f : ℝ) :
    Continuous (netCurrentDensity j₀ αₐ α_c n f) :=
  (contDiff_netCurrentDensity j₀ αₐ α_c n f).continuous

/-- If `0 < j₀`, `0 < αₐ`, `0 < α_c`, `0 < n` and `0 < f`, the net current density tends to
`+∞` as `η → +∞`. -/
theorem tendsto_netCurrentDensity_atTop {j₀ αₐ α_c n f : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) :
    Tendsto (netCurrentDensity j₀ αₐ α_c n f) atTop atTop := by
  have hlin : Tendsto (fun η : ℝ ↦ αₐ * n * f * η) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos (mul_pos ha hn) hf)
  have hlow : Tendsto (fun η : ℝ ↦ j₀ * (Real.exp (αₐ * n * f * η) - 1)) atTop atTop := by
    have h1 := tendsto_atTop_add_const_right atTop (-1) (Real.tendsto_exp_atTop.comp hlin)
    simpa only [Function.comp_apply, ← sub_eq_add_neg] using h1.const_mul_atTop hj
  apply tendsto_atTop_mono' atTop _ hlow
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with η hη
  unfold netCurrentDensity
  apply mul_le_mul_of_nonneg_left _ hj.le
  apply sub_le_sub_left
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (mul_pos (mul_pos hc hn) hf).le hη

/-- If `0 < j₀`, `0 < αₐ`, `0 < α_c`, `0 < n` and `0 < f`, the net current density tends to
`-∞` as `η → -∞`. -/
theorem tendsto_netCurrentDensity_atBot {j₀ αₐ α_c n f : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) :
    Tendsto (netCurrentDensity j₀ αₐ α_c n f) atBot atBot := by
  have hlin : Tendsto (fun η : ℝ ↦ -(α_c * n * f * η)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot (mul_pos (mul_pos hc hn) hf))
  have hup : Tendsto (fun η : ℝ ↦ j₀ * (1 - Real.exp (-(α_c * n * f * η)))) atBot atBot := by
    have h1 := tendsto_neg_atTop_atBot.comp
      ((Real.tendsto_exp_atTop.comp hlin).const_mul_atTop hj)
    have h2 := tendsto_atBot_add_const_left atBot j₀ h1
    refine h2.congr fun η ↦ ?_
    simp only [Function.comp_apply]
    ring
  apply tendsto_atBot_mono' atBot _ hup
  filter_upwards [eventually_le_atBot (0 : ℝ)] with η hη
  unfold netCurrentDensity
  apply mul_le_mul_of_nonneg_left _ hj.le
  apply sub_le_sub_right
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos ha hn) hf).le hη

/-- If `0 < j₀`, `0 < αₐ`, `0 < α_c`, `0 < n` and `0 < f`, the net current density is a
bijection of `ℝ` onto `ℝ`: every real current density is reached at exactly one overpotential. -/
theorem bijective_netCurrentDensity {j₀ αₐ α_c n f : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) :
    Function.Bijective (netCurrentDensity j₀ αₐ α_c n f) :=
  ⟨(strictMono_netCurrentDensity hj ha hc hn hf).injective,
    (continuous_netCurrentDensity j₀ αₐ α_c n f).surjective
      (tendsto_netCurrentDensity_atTop hj ha hc hn hf)
      (tendsto_netCurrentDensity_atBot hj ha hc hn hf)⟩

/-- If `0 < R` and `0 < T`, then with `αₐ = α_c = 1 / 2` and `f = F / (R T)` the net current
density is `2 * j₀ * sinh (n * F * η / (2 * R * T))`, for arbitrary real `j₀`, `F`, `n` and `η`.

Source: Bazant's 10.626 lecture notes (2011), Lecture 13, Sec. 3C, p. 4, write the symmetric
Butler–Volmer law as a hyperbolic sine. -/
theorem netCurrentDensity_half_half {j₀ F R T : ℝ} (hR : 0 < R) (hT : 0 < T) (n η : ℝ) :
    netCurrentDensity j₀ (1 / 2) (1 / 2) n (F / (R * T)) η =
      2 * j₀ * Real.sinh (n * F * η / (2 * R * T)) := by
  rw [netCurrentDensity_symmetric]
  congr 2
  field_simp

/-- If `0 < j₀`, `0 < F`, `0 < R`, `0 < T` and `0 < n`, then with `αₐ = α_c = 1 / 2` and
`f = F / (R T)` the overpotential `2 * R * T / (n * F) * arsinh (j̄ / (2 * j₀))` gives the net
current density `j̄`, for every real `j̄`.

Source: Bazant's 10.626 lecture notes (2011), Lecture 13, Sec. 3C, p. 4, invert the symmetric
law with the inverse hyperbolic sine. -/
theorem netCurrentDensity_half_half_arsinh {j₀ F R T : ℝ} (hj : 0 < j₀) (hF : 0 < F)
    (hR : 0 < R) (hT : 0 < T) {n : ℝ} (hn : 0 < n) (jbar : ℝ) :
    netCurrentDensity j₀ (1 / 2) (1 / 2) n (F / (R * T))
      (2 * R * T / (n * F) * Real.arsinh (jbar / (2 * j₀))) = jbar := by
  rw [netCurrentDensity_half_half hR hT]
  have hx : n * F * (2 * R * T / (n * F) * Real.arsinh (jbar / (2 * j₀))) / (2 * R * T) =
      Real.arsinh (jbar / (2 * j₀)) := by
    field_simp
  rw [hx, Real.sinh_arsinh]
  field_simp

/-- If `0 < j₀`, `0 < F`, `0 < R`, `0 < T` and `0 < n`, then with `αₐ = α_c = 1 / 2` and
`f = F / (R T)`, applying `j̄ ↦ 2 * R * T / (n * F) * arsinh (j̄ / (2 * j₀))` to the net current
density at `η` gives back `η`, for every real `η`. -/
theorem arsinh_netCurrentDensity_half_half {j₀ F R T : ℝ} (hj : 0 < j₀) (hF : 0 < F)
    (hR : 0 < R) (hT : 0 < T) {n : ℝ} (hn : 0 < n) (η : ℝ) :
    2 * R * T / (n * F) *
      Real.arsinh (netCurrentDensity j₀ (1 / 2) (1 / 2) n (F / (R * T)) η / (2 * j₀)) = η := by
  rw [netCurrentDensity_half_half hR hT]
  have hx : 2 * j₀ * Real.sinh (n * F * η / (2 * R * T)) / (2 * j₀) =
      Real.sinh (n * F * η / (2 * R * T)) := by
    field_simp
  rw [hx, Real.arsinh_sinh]
  field_simp

/-- Inverse of the Butler–Volmer relation. Let `j₀ > 0`, `αₐ > 0`, `α_c > 0`, an integer
`n ≥ 1`, `F > 0`, `R > 0` and `T > 0`, and put `f = F / (R T)`.

* For `αₐ = α_c = 1 / 2` the net current density is `j(η) = 2 j₀ sinh (n F η / (2 R T))`, and
  `η(j̄) = (2 R T / (n F)) arsinh (j̄ / (2 j₀))` inverts it: `j (η j̄) = j̄` for every real `j̄`
  and `η (j η) = η` for every real `η`.
* For the given coefficients, with neither equality nor `αₐ + α_c = 1` assumed, the net current
  density `j(η) = j₀ (exp (αₐ n f η) - exp (-(α_c n f η)))` is infinitely differentiable and
  strictly increasing, `j 0 = 0`, `j` tends to `+∞` as `η → +∞` and to `-∞` as `η → -∞`, and
  `j` is a bijection of `ℝ` onto `ℝ`. So every real current density `j̄` is reached at exactly
  one overpotential `η`, which is positive, zero or negative exactly when `j̄` is.

Source: the law is Bazant, Accounts of Chemical Research 46 (2013), Eq. (27) in
arXiv:1208.1587v5 (written there with reduction counted positively); the symmetric case as a
hyperbolic sine and its inversion are in Bazant's 10.626 lecture notes (2011), Lecture 13,
Sec. 3C, p. 4. The statement for general positive coefficients is derived here. -/
theorem inverse_of_butlerVolmer_relation {j₀ αₐ α_c F R T : ℝ} {n : ℕ} (hj : 0 < j₀)
    (ha : 0 < αₐ) (hc : 0 < α_c) (hn : 1 ≤ n) (hF : 0 < F) (hR : 0 < R) (hT : 0 < T) :
    ((∀ η : ℝ, netCurrentDensity j₀ (1 / 2) (1 / 2) n (F / (R * T)) η =
        2 * j₀ * Real.sinh (n * F * η / (2 * R * T))) ∧
      (∀ jbar : ℝ, netCurrentDensity j₀ (1 / 2) (1 / 2) n (F / (R * T))
        (2 * R * T / (n * F) * Real.arsinh (jbar / (2 * j₀))) = jbar) ∧
      (∀ η : ℝ, 2 * R * T / (n * F) *
        Real.arsinh (netCurrentDensity j₀ (1 / 2) (1 / 2) n (F / (R * T)) η / (2 * j₀)) = η)) ∧
    (ContDiff ℝ ∞ (netCurrentDensity j₀ αₐ α_c n (F / (R * T))) ∧
      StrictMono (netCurrentDensity j₀ αₐ α_c n (F / (R * T))) ∧
      netCurrentDensity j₀ αₐ α_c n (F / (R * T)) 0 = 0 ∧
      Tendsto (netCurrentDensity j₀ αₐ α_c n (F / (R * T))) atTop atTop ∧
      Tendsto (netCurrentDensity j₀ αₐ α_c n (F / (R * T))) atBot atBot ∧
      Function.Bijective (netCurrentDensity j₀ αₐ α_c n (F / (R * T))) ∧
      (∀ jbar : ℝ, ∃! η : ℝ, netCurrentDensity j₀ αₐ α_c n (F / (R * T)) η = jbar) ∧
      (∀ η : ℝ, (0 < η ↔ 0 < netCurrentDensity j₀ αₐ α_c n (F / (R * T)) η) ∧
        (η = 0 ↔ netCurrentDensity j₀ αₐ α_c n (F / (R * T)) η = 0) ∧
        (η < 0 ↔ netCurrentDensity j₀ αₐ α_c n (F / (R * T)) η < 0))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : 0 < F / (R * T) := div_pos hF (mul_pos hR hT)
  have hbij := bijective_netCurrentDensity hj ha hc hn' hf
  refine ⟨⟨fun η ↦ netCurrentDensity_half_half hR hT n η,
      netCurrentDensity_half_half_arsinh hj hF hR hT hn',
      arsinh_netCurrentDensity_half_half hj hF hR hT hn'⟩,
    contDiff_netCurrentDensity _ _ _ _ _, strictMono_netCurrentDensity hj ha hc hn' hf,
    netCurrentDensity_zero _ _ _ _ _, tendsto_netCurrentDensity_atTop hj ha hc hn' hf,
    tendsto_netCurrentDensity_atBot hj ha hc hn' hf, hbij, hbij.existsUnique, fun η ↦ ?_⟩
  exact ⟨(netCurrentDensity_pos_iff hj ha hc hn' hf).symm,
    (netCurrentDensity_eq_zero_iff hj ha hc hn' hf).symm,
    (netCurrentDensity_neg_iff hj ha hc hn' hf).symm⟩

end Domains.Chemistry.Kinetics.ButlerVolmer
