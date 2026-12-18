/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower bound on the tilted logarithmic moment

At a positive exponent where a nonnegative random variable has unit power moment, the
mean square displacement of the half power from one controls the logarithmic moment
under the power tilt. This gives a positive normalization in random recursion tail laws
without assuming a density or excluding an atom at zero.
-/

namespace MathlibExt.Probability

open MeasureTheory Real Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {α : ℝ}

private theorem tilt_gap {x : ℝ} (hx : 0 ≤ x) (ha : 0 < α) :
    (x ^ (α / 2) - 1) ^ 2 ≤ α * (x ^ α * log x) - x ^ α + 1 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_rpow ha.ne', zero_rpow (half_pos ha).ne']
    norm_num
  have he : x ^ α * exp (-(log x * α) / 2) = x ^ (α / 2) := by
    rw [rpow_def_of_pos h, rpow_def_of_pos h, ← exp_add]
    congr 1
    ring
  have hsq : (x ^ (α / 2)) ^ 2 = x ^ α := by
    rw [sq, ← rpow_add h, add_halves]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (-(log x * α) / 2))
    (rpow_nonneg hx α)
  rw [he] at ht
  linarith only [ht, hsq]

private theorem tilt_integrable (hX : Measurable X) (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hlog : Integrable (fun ω => X ω ^ α * |log (X ω)|) μ) :
    Integrable (fun ω => X ω ^ α * log (X ω)) μ := by
  refine hlog.mono' ((hX.pow_const α).mul hX.log).aestronglyMeasurable ?_
  filter_upwards [h0] with ω hω
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg hω α)]

private theorem power_integrable (h : (∫ ω, X ω ^ α ∂μ) = 1) :
    Integrable (fun ω => X ω ^ α) μ := by
  by_contra hn
  rw [integral_undef hn] at h
  exact zero_ne_one h

variable [IsProbabilityMeasure μ]

/-- **Quantitative tilt bound.** For a measurable a.s. nonnegative random variable `X`,
assume `α > 0`, `E[X^α] = 1` and `X^α |log X|` integrable. The mean square of
`X^(α/2) − 1` is finite and at most `α E[X^α log X]`. At zero, the weighted logarithm
is taken as zero. Derived here from the supporting line to the exponential. -/
public theorem tilted_log_moment_bound (hX : Measurable X) (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (ha : 0 < α) (h : (∫ ω, X ω ^ α ∂μ) = 1)
    (hlog : Integrable (fun ω => X ω ^ α * |log (X ω)|) μ) :
    Integrable (fun ω => (X ω ^ (α / 2) - 1) ^ 2) μ ∧
    (∫ ω, (X ω ^ (α / 2) - 1) ^ 2 ∂μ) ≤ α * ∫ ω, X ω ^ α * log (X ω) ∂μ := by
  have ht := (tilt_integrable hX h0 hlog).const_mul α
  have hu := power_integrable h
  have hv := (ht.sub hu).add (integrable_const (1 : ℝ))
  have hg : (fun ω => (X ω ^ (α / 2) - 1) ^ 2) ≤ᵐ[μ]
      (fun ω => α * (X ω ^ α * log (X ω)) - X ω ^ α + 1) :=
    h0.mono fun _ hω => tilt_gap hω ha
  have hi : Integrable (fun ω => (X ω ^ (α / 2) - 1) ^ 2) μ := by
    refine hv.mono' (((hX.pow_const (α / 2)).sub_const 1).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hg] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  refine ⟨hi, (integral_mono_ae hi hv hg).trans_eq ?_⟩
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [integral_add (show Integrable (fun ω => α * (X ω ^ α * log (X ω)) - X ω ^ α) μ from
    ht.sub hu) (integrable_const _), integral_sub ht hu, integral_const_mul, h]
  simp

private theorem half_power_eq_one {x : ℝ} (hx : 0 ≤ x) (ha : 0 < α)
    (he : (x ^ (α / 2) - 1) ^ 2 = 0) : x = 1 := by
  have he' := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  rcases lt_trichotomy x 1 with h | h | h
  · have hl := rpow_lt_rpow hx h (half_pos ha)
    rw [he', one_rpow] at hl
    exact (lt_irrefl _ hl).elim
  · exact h
  · have hl := rpow_lt_rpow zero_le_one h (half_pos ha)
    rw [he', one_rpow] at hl
    exact (lt_irrefl _ hl).elim

/-- **Strict positivity under the power tilt.** Suppose `X` is measurable, a.s. nonnegative,
`α > 0`, `E[X^α] = 1` and `X^α |log X|` is integrable. Then `E[X^α log X]` is strictly
positive exactly when `X` is not almost surely one. Derived here from the quantitative
bound, including the possibility that `X` vanishes on a set of positive probability. -/
public theorem tilted_log_moment_pos_iff (hX : Measurable X) (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (ha : 0 < α) (h : (∫ ω, X ω ^ α ∂μ) = 1)
    (hlog : Integrable (fun ω => X ω ^ α * |log (X ω)|) μ) :
    0 < (∫ ω, X ω ^ α * log (X ω) ∂μ) ↔ ¬ ∀ᵐ ω ∂μ, X ω = 1 := by
  constructor
  · intro hpos hone
    have he : (fun ω => X ω ^ α * log (X ω)) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hone] with ω hω
      simp [hω]
    rw [integral_congr_ae he, integral_zero] at hpos
    exact (lt_irrefl _ hpos)
  · intro hne
    obtain ⟨hi, hb⟩ := tilted_log_moment_bound hX h0 ha h hlog
    have hn : 0 ≤ᵐ[μ] (fun ω => (X ω ^ (α / 2) - 1) ^ 2) :=
      Eventually.of_forall fun _ => sq_nonneg _
    by_contra! hle
    have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
      (le_antisymm (hb.trans (mul_nonpos_of_nonneg_of_nonpos ha.le hle)) (integral_nonneg_of_ae hn))
    apply hne
    filter_upwards [h0, he] with ω hω heq
    exact half_power_eq_one hω ha heq

omit [IsProbabilityMeasure μ] in
/-- **Supporting line for the power moments.** For a measurable a.s. nonnegative `X` on
a measure space, assume `α > 0`, `∫ X^α = 1` and `X^α |log X|` integrable. At any `β > 0`
with `X^β` integrable, its integral lies above the line through `(α, 1)` of slope `∫ X^α log X`.
Derived here from the exponential inequality, without differentiating an integral. -/
public theorem moment_lower_of_tilt (hX : Measurable X) (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (ha : 0 < α) (h : (∫ ω, X ω ^ α ∂μ) = 1)
    (hlog : Integrable (fun ω => X ω ^ α * |log (X ω)|) μ)
    {β : ℝ} (hb : 0 < β) (hi : Integrable (fun ω => X ω ^ β) μ) :
    1 + (β - α) * (∫ ω, X ω ^ α * log (X ω) ∂μ) ≤ ∫ ω, X ω ^ β ∂μ := by
  have ht := (tilt_integrable hX h0 hlog).const_mul (β - α)
  have hu := power_integrable h
  rw [← integral_const_mul, ← h, ← integral_add hu ht]
  refine integral_mono_ae (hu.add ht) hi ?_
  filter_upwards [h0] with ω hω
  change X ω ^ α + (β - α) * (X ω ^ α * log (X ω)) ≤ X ω ^ β
  rcases hω.eq_or_lt with he | he
  · rw [← he, zero_rpow ha.ne', zero_rpow hb.ne']
    simp
  have heq : X ω ^ α * exp (log (X ω) * (β - α)) = X ω ^ β := by
    rw [rpow_def_of_pos he, rpow_def_of_pos he, ← exp_add]
    congr 1
    ring
  have ht' := mul_le_mul_of_nonneg_left (add_one_le_exp (log (X ω) * (β - α)))
    (rpow_nonneg he.le α)
  rw [heq] at ht'
  linarith only [ht']

end MathlibExt.Probability
