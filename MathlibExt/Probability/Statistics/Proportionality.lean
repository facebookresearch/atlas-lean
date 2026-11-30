/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.StandardizedSelection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proportionality of log amounts

The sum and difference of two log amounts measure joint and relative variation, respectively.
Their normalized variance contrast is the symmetric proportionality coefficient of Erb and
Notredame, *How should we measure proportionality on relative gene expression data?*,
Theory in Biosciences 135 (2016), equations (1)–(2) and Proposition 1,
<https://doi.org/10.1007/s12064-015-0220-8>. The coefficient has a statistical interpretation
for square-integrable variables when their variances do not both vanish. Its extreme values
characterize almost-sure relationships, not pointwise identities on null sets. In Proposition
1(iii) the transformed slope is the square root of a variance ratio: the ratio itself, not
its square root as in intermediate terms of appendix equation (16), enters the identities.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The excess of sum variance over difference variance, divided by their total.
Division is totalized; if both logs are constant almost surely, the value is not a statistical
coefficient. -/
noncomputable def proportionality (μ : Measure Ω) (A B : Ω → ℝ) : ℝ :=
  (Var[A + B; μ] - Var[A - B; μ]) / (Var[A + B; μ] + Var[A - B; μ])

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Ω → ℝ}

/-- The variance contrast equals covariance divided by the arithmetic mean of the two variances
(equation (2)), including the algebraic convention at a zero denominator. -/
theorem proportionality_eq_covariance (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    proportionality μ A B = 2 * cov[A, B; μ] / (Var[A; μ] + Var[B; μ]) := by
  rw [proportionality, variance_add hA hB, variance_sub hA hB]
  convert (mul_div_mul_left (2 * cov[A, B; μ]) (Var[A; μ] + Var[B; μ])
    (two_ne_zero : (2 : ℝ) ≠ 0)) using 2 <;> ring

/-- Proposition 1(i): normalized log-ratio variance measures the deficit from one. -/
theorem proportionality_eq_one_sub (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) : proportionality μ A B =
      1 - Var[A - B; μ] / (Var[A; μ] + Var[B; μ]) := by
  rw [proportionality_eq_covariance hA hB, variance_sub hA hB]
  field_simp [h.ne']
  ring

/-- The excess above minus one is the normalized variance of the sum. -/
theorem one_add_proportionality (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) : 1 + proportionality μ A B =
      Var[A + B; μ] / (Var[A; μ] + Var[B; μ]) := by
  rw [proportionality_eq_covariance hA hB, variance_add hA hB]
  field_simp [h.ne']
  ring

/-- On its statistical domain the coefficient lies between minus one and one, inclusive. -/
theorem proportionality_mem_Icc (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) : proportionality μ A B ∈ Set.Icc (-1) 1 := by
  constructor
  · have := one_add_proportionality hA hB h
    linarith [div_nonneg (variance_nonneg (A + B) μ) h.le]
  · rw [proportionality_eq_one_sub hA hB h]
    linarith [div_nonneg (variance_nonneg (A - B) μ) h.le]

private theorem variance_zero_iff_constant {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[X; μ] = 0 ↔ ∃ c : ℝ, ∀ᵐ ω ∂μ, X ω = c := by
  constructor
  · intro h
    exact ⟨_, ae_eq_integral_of_variance_eq_zero hX h⟩
  · rintro ⟨c, hc⟩
    rw [variance_congr (Y := fun _ ↦ c) hc, ← covariance_self aemeasurable_const,
      covariance_const_left]

/-- Perfect proportionality means a fixed additive offset between the logs, almost surely. -/
theorem proportionality_eq_one_iff (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) : proportionality μ A B = 1 ↔
      ∃ c : ℝ, ∀ᵐ ω ∂μ, A ω - B ω = c := by
  change proportionality μ A B = 1 ↔ ∃ c : ℝ, ∀ᵐ ω ∂μ, (A - B) ω = c
  rw [← variance_zero_iff_constant (hA.sub hB), proportionality_eq_one_sub hA hB h]
  constructor
  · intro he
    have hz : Var[A - B; μ] / (Var[A; μ] + Var[B; μ]) = 0 := by linarith
    exact (div_eq_zero_iff.mp hz).resolve_right h.ne'
  · intro he
    simp [he]

/-- The negative endpoint means a fixed sum of the two logs, almost surely. -/
theorem proportionality_eq_neg_one_iff (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) : proportionality μ A B = -1 ↔
      ∃ c : ℝ, ∀ᵐ ω ∂μ, A ω + B ω = c := by
  change proportionality μ A B = -1 ↔ ∃ c : ℝ, ∀ᵐ ω ∂μ, (A + B) ω = c
  rw [← variance_zero_iff_constant (hA.add hB)]
  have hs := one_add_proportionality hA hB h
  constructor
  · intro he
    have hz : Var[A + B; μ] / (Var[A; μ] + Var[B; μ]) = 0 := by linarith
    exact (div_eq_zero_iff.mp hz).resolve_right h.ne'
  · intro he
    rw [he, zero_div] at hs
    linarith

/-- Proposition 1(ii): unequal standard deviations attenuate the Pearson correlation.
Here `β` is the unsigned ratio of standard deviations. -/
theorem proportionality_eq_pearson (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hu : 0 < Var[A; μ]) (hv : 0 < Var[B; μ]) :
    let β := √(Var[B; μ] / Var[A; μ])
    proportionality μ A B = 2 * pearsonRatio μ A B / (β + 1 / β) := by
  dsimp only
  rw [proportionality_eq_covariance hA hB, pearsonRatio, populationSD, populationSD,
    Real.sqrt_div hv.le]
  set x := √Var[A; μ]
  set y := √Var[B; μ]
  have hx : 0 < x := Real.sqrt_pos.2 hu
  have hy : 0 < y := Real.sqrt_pos.2 hv
  rw [← Real.sq_sqrt hu.le, ← Real.sq_sqrt hv.le]
  change 2 * _ / (x ^ 2 + y ^ 2) = 2 * (_ / (x * y)) / (y / x + 1 / (y / x))
  field_simp
  ring

/-- Equation (1) for the asymmetric statistic, with the same unsigned slope and ordinary
population Pearson correlation as in Proposition 1(ii). -/
theorem variance_sub_div_eq_pearson (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hu : 0 < Var[A; μ]) (hv : 0 < Var[B; μ]) :
    let β := √(Var[B; μ] / Var[A; μ])
    Var[A - B; μ] / Var[A; μ] = 1 + β ^ 2 - 2 * β * pearsonRatio μ A B := by
  dsimp only
  rw [variance_sub hA hB, pearsonRatio, populationSD, populationSD, Real.sqrt_div hv.le]
  set x := √Var[A; μ]
  set y := √Var[B; μ]
  have hx : 0 < x := Real.sqrt_pos.2 hu
  have hy : 0 < y := Real.sqrt_pos.2 hv
  rw [← Real.sq_sqrt hu.le, ← Real.sq_sqrt hv.le]
  change (x ^ 2 - 2 * _ + y ^ 2) / x ^ 2 = 1 + (y / x) ^ 2 - 2 * (y / x) * (_ / (x * y))
  field_simp
  ring

/-- The asymmetric variance quotient needs only a positive first variance to be recovered
from the symmetric coefficient. -/
theorem variance_sub_div_eq_proportionality (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hu : 0 < Var[A; μ]) :
    Var[A - B; μ] / Var[A; μ] = (1 - proportionality μ A B) *
      (1 + (√(Var[B; μ] / Var[A; μ])) ^ 2) := by
  have h := add_pos_of_pos_of_nonneg hu (variance_nonneg B μ)
  rw [Real.sq_sqrt (div_nonneg (variance_nonneg B μ) hu.le), proportionality_eq_one_sub hA hB h]
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
/-- Proposition 1(iii) uses the ratio of variances (the **square** of the transformed slope).
The difference may have zero variance in this form. -/
theorem proportionality_eq_variance_ratio (hs : 0 < Var[A + B; μ]) :
    let T := Var[A - B; μ] / Var[A + B; μ]
    proportionality μ A B = (1 - T) / (1 + T) := by
  dsimp only
  rw [proportionality, sub_div' hs.ne', add_div' _ _ _ hs.ne']
  simp [div_div_div_cancel_right₀, hs.ne']

omit [IsProbabilityMeasure μ] in
/-- The reciprocal form of Proposition 1(iii) additionally needs a positive variance ratio. -/
theorem proportionality_eq_reciprocal (hs : 0 < Var[A + B; μ])
    (hT : 0 < Var[A - B; μ] / Var[A + B; μ]) :
    let T := Var[A - B; μ] / Var[A + B; μ]
    proportionality μ A B = 1 - 2 / (1 + 1 / T) := by
  rw [proportionality_eq_variance_ratio hs]
  dsimp only
  set T := Var[A - B; μ] / Var[A + B; μ]
  field_simp
  ring

/-- Proposition 1(iv) in variance coordinates. The difference is oriented as `A - B`.
Neither transformed variance is individually required to be positive. -/
theorem proportionality_sum_sub (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) :
    proportionality μ (A + B) (A - B) = (Var[A; μ] - Var[B; μ]) / (Var[A; μ] + Var[B; μ]) := by
  rw [proportionality_eq_covariance (hA.add hB) (hA.sub hB),
    covariance_add_left hA hB (hA.sub hB), covariance_sub_right hA hA hB,
    covariance_sub_right hB hA hB, covariance_self hA.aemeasurable,
    covariance_self hB.aemeasurable, covariance_comm B A, variance_add hA hB, variance_sub hA hB]
  have hd : 0 < Var[A; μ] + 2 * cov[A, B; μ] + Var[B; μ] +
      (Var[A; μ] - 2 * cov[A, B; μ] + Var[B; μ]) := by linarith
  field_simp
  ring

/-- Proposition 1(iv) in the original unsigned slope coordinate. -/
theorem proportionality_sum_sub_eq_slope (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hu : 0 < Var[A; μ]) :
    let β := √(Var[B; μ] / Var[A; μ])
    proportionality μ (A + B) (A - B) = (1 - β ^ 2) / (1 + β ^ 2) := by
  have hv := variance_nonneg B μ
  have h := add_pos_of_pos_of_nonneg hu hv
  dsimp only
  rw [Real.sq_sqrt (div_nonneg hv hu.le), proportionality_sum_sub hA hB h]
  field_simp

variable {X Y : Ω → ℝ}

/-- The logs of positive amounts have coefficient one precisely when the ratio is almost surely a
single positive real number. Positivity and equality are only needed almost surely. -/
theorem proportionality_log_eq_one_iff
    (hX : ∀ᵐ ω ∂μ, 0 < X ω) (hY : ∀ᵐ ω ∂μ, 0 < Y ω)
    (hA : MemLp (Real.log ∘ X) 2 μ) (hB : MemLp (Real.log ∘ Y) 2 μ)
    (h : 0 < Var[Real.log ∘ X; μ] + Var[Real.log ∘ Y; μ]) :
    proportionality μ (Real.log ∘ X) (Real.log ∘ Y) = 1 ↔
      ∃ k : ℝ, 0 < k ∧ ∀ᵐ ω ∂μ, X ω / Y ω = k := by
  rw [proportionality_eq_one_iff hA hB h]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Real.exp c, Real.exp_pos c, ?_⟩
    filter_upwards [hX, hY, hc] with ω hx hy he
    simpa only [Function.comp_apply, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
      using congrArg Real.exp he
  · rintro ⟨k, _, hk⟩
    refine ⟨Real.log k, ?_⟩
    filter_upwards [hX, hY, hk] with ω hx hy he
    simpa only [Function.comp_apply, Real.log_div hx.ne' hy.ne'] using congrArg Real.log he

/-- At the negative endpoint the positive amounts have almost surely constant product. -/
theorem proportionality_log_eq_neg_one_iff
    (hX : ∀ᵐ ω ∂μ, 0 < X ω) (hY : ∀ᵐ ω ∂μ, 0 < Y ω)
    (hA : MemLp (Real.log ∘ X) 2 μ) (hB : MemLp (Real.log ∘ Y) 2 μ)
    (h : 0 < Var[Real.log ∘ X; μ] + Var[Real.log ∘ Y; μ]) :
    proportionality μ (Real.log ∘ X) (Real.log ∘ Y) = -1 ↔
      ∃ k : ℝ, 0 < k ∧ ∀ᵐ ω ∂μ, X ω * Y ω = k := by
  rw [proportionality_eq_neg_one_iff hA hB h]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Real.exp c, Real.exp_pos c, ?_⟩
    filter_upwards [hX, hY, hc] with ω hx hy he
    simpa only [Function.comp_apply, Real.exp_add, Real.exp_log hx, Real.exp_log hy]
      using congrArg Real.exp he
  · rintro ⟨k, _, hk⟩
    refine ⟨Real.log k, ?_⟩
    filter_upwards [hX, hY, hk] with ω hx hy he
    simpa only [Function.comp_apply, Real.log_mul hx.ne' hy.ne'] using congrArg Real.log he

omit [IsProbabilityMeasure μ] in
/-- Dividing both amounts by the same positive random reference preserves their log difference.
This does not assert that it preserves either individual variance. -/
theorem log_sub_log_div_common {Z : Ω → ℝ} (hX : ∀ᵐ ω ∂μ, 0 < X ω)
    (hY : ∀ᵐ ω ∂μ, 0 < Y ω) (hZ : ∀ᵐ ω ∂μ, 0 < Z ω) :
    ∀ᵐ ω ∂μ, Real.log (X ω / Z ω) - Real.log (Y ω / Z ω) = Real.log (X ω / Y ω) := by
  filter_upwards [hX, hY, hZ] with ω hx hy hz
  rw [Real.log_div hx.ne' hz.ne', Real.log_div hy.ne' hz.ne', Real.log_div hx.ne' hy.ne']
  ring

/-- Unlike a random reference, a deterministic positive divisor preserves proportionality.
The two divisors can even be different constants. -/
theorem proportionality_log_div_const (hX : ∀ᵐ ω ∂μ, 0 < X ω) (hY : ∀ᵐ ω ∂μ, 0 < Y ω)
    (hA : MemLp (Real.log ∘ X) 2 μ) (hB : MemLp (Real.log ∘ Y) 2 μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    proportionality μ (fun ω ↦ Real.log (X ω / a)) (fun ω ↦ Real.log (Y ω / b)) =
      proportionality μ (Real.log ∘ X) (Real.log ∘ Y) := by
  have hadd : (fun ω ↦ Real.log (X ω / a)) + (fun ω ↦ Real.log (Y ω / b)) =ᵐ[μ]
      fun ω ↦ ((Real.log ∘ X) + (Real.log ∘ Y)) ω - (Real.log a + Real.log b) := by
    filter_upwards [hX, hY] with ω hx hy
    simp only [Pi.add_apply, Function.comp_apply, Real.log_div hx.ne' ha.ne',
      Real.log_div hy.ne' hb.ne']
    ring
  have hsub : (fun ω ↦ Real.log (X ω / a)) - (fun ω ↦ Real.log (Y ω / b)) =ᵐ[μ]
      fun ω ↦ ((Real.log ∘ X) - (Real.log ∘ Y)) ω - (Real.log a - Real.log b) := by
    filter_upwards [hX, hY] with ω hx hy
    simp only [Pi.sub_apply, Function.comp_apply, Real.log_div hx.ne' ha.ne',
      Real.log_div hy.ne' hb.ne']
    ring
  rw [proportionality, proportionality, variance_congr hadd, variance_congr hsub,
    variance_sub_const (hA.add hB).aestronglyMeasurable,
    variance_sub_const (hA.sub hB).aestronglyMeasurable]

end ProbabilityTheory
