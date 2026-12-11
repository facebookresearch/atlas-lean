/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Detecting constants with continuous tests of mean zero

Subtracting the mean of a test makes its integral zero without changing its pairing with a
centered function. Approximation of closed-set indicators then determines the function almost
everywhere.
-/

public section

open Set MeasureTheory Filter
open scoped Topology NNReal unitInterval BoundedContinuousFunction

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

private lemma centered_pairing_eq_zero {g : X → ℝ} (hg : Integrable g μ)
    (h : ∀ f : X →ᵇ ℝ, (∫ x, f x ∂μ) = 0 → (∫ x, f x * g x ∂μ) = 0) (f : X →ᵇ ℝ) :
    (∫ x, f x * (g x - ∫ y, g y ∂μ) ∂μ) = 0 := by
  let c := ∫ x, f x ∂μ
  let φ : X →ᵇ ℝ := f - BoundedContinuousFunction.const X c
  have hφ (x : X) : φ x = f x - c := rfl
  have hf := f.integrable μ
  have hfg := hg.bdd_mul f.continuous.aestronglyMeasurable
    (Eventually.of_forall f.norm_coe_le_norm)
  have hc : (∫ x, φ x ∂μ) = 0 := by
    simp_rw [hφ]
    rw [integral_sub hf (integrable_const _), integral_const]
    simp [c]
  have hh := h φ hc
  simp_rw [hφ, sub_mul] at hh
  rw [integral_sub hfg (hg.const_mul _), integral_const_mul] at hh
  simp_rw [mul_sub]
  rwa [integral_sub hfg (hf.mul_const _), integral_mul_const]

/-- **Zero-mean bounded continuous tests characterize almost-everywhere constants.**
Let $g$ be integrable under a Borel probability measure on a space where each closed-set
indicator is a pointwise limit of $[0,1]$-valued continuous functions that approximate it from
above. Then $g$ equals its mean almost everywhere if and only if $\int fg=0$ for every bounded
continuous real function $f$ with $\int f=0$.

Source: The unit-interval case is posed as an exercise in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, §8.3, Exercise 8.10, p. 76, https://bass.math.uconn.edu/. The
hint on p. 431 centers the test and identifies the function with its mean by approximating
indicators. The equivalence for integrable functions on the stated Borel probability spaces is
derived here. -/
theorem ae_eq_mean_iff_zero_mean_continuous_tests [HasOuterApproxClosed X]
    {g : X → ℝ} (hg : Integrable g μ) :
    (g =ᵐ[μ] fun _ ↦ ∫ y, g y ∂μ) ↔
      ∀ f : X →ᵇ ℝ, (∫ x, f x ∂μ) = 0 → (∫ x, f x * g x ∂μ) = 0 := by
  constructor
  · intro he f hf
    calc
      _ = ∫ x, f x * (∫ y, g y ∂μ) ∂μ := integral_congr_ae (he.mono fun x hx ↦ by rw [hx])
      _ = 0 := by rw [integral_mul_const, hf, zero_mul]
  · intro h
    let G (x : X) := g x - ∫ y, g y ∂μ
    have hG : Integrable G μ := hg.sub (integrable_const _)
    have hz : G =ᵐ[μ] 0 := by
      apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hG
      intro s hs
      let F (n : ℕ) : X →ᵇ ℝ :=
        ⟨⟨fun x ↦ (hs.apprSeq n x : ℝ), NNReal.continuous_coe.comp (hs.apprSeq n).continuous⟩,
          (hs.apprSeq n).map_bounded'⟩
      have hm (n : ℕ) (x : X) : ‖F n x‖ ≤ 1 := by
        change |((hs.apprSeq n x : ℝ≥0) : ℝ)| ≤ 1
        rw [abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hs n x
      have ht : Tendsto (fun n ↦ ∫ x, F n x * G x ∂μ) atTop (𝓝 (∫ x in s, G x ∂μ)) := by
        rw [← integral_indicator hs.measurableSet]
        apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖G x‖)
          (fun n ↦ (F n).continuous.aestronglyMeasurable.mul hG.1) hG.norm
        · exact fun n ↦ Eventually.of_forall fun x ↦ by
            rw [Pi.mul_apply, norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hm n x)
        · apply Eventually.of_forall
          intro x
          have he := tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hs) x
          have hl := (NNReal.continuous_coe.continuousAt.tendsto.comp he).mul_const (G x)
          convert hl using 1
          · rfl
          · by_cases hx : x ∈ s <;> simp [hx]
      have he (n : ℕ) : (∫ x, F n x * G x ∂μ) = 0 := centered_pairing_eq_zero hg h (F n)
      exact tendsto_nhds_unique (by simpa only [he] using ht) tendsto_const_nhds
    filter_upwards [hz] with x hx
    exact sub_eq_zero.mp hx

/-- **A bounded function annihilating zero-mean continuous tests is constant almost everywhere.**
Suppose $g:[0,1]\to\mathbb R$ is bounded and Lebesgue measurable. If its product with each
continuous real $f$ of integral zero has integral zero, then $g$ equals a constant almost
everywhere for Lebesgue measure on the unit interval.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, §8.3, Exercise 8.10, p. 76, https://bass.math.uconn.edu/. The hint on p. 431 subtracts means
and uses continuous approximations of indicators to show that the centered function vanishes
almost everywhere. -/
theorem exists_ae_const_of_zero_mean_interval_tests {g : I → ℝ} (hg : AEMeasurable g volume)
    (hb : ∃ B : ℝ, ∀ x, |g x| ≤ B)
    (h : ∀ f : I → ℝ, Continuous f → (∫ x, f x) = 0 → (∫ x, f x * g x) = 0) :
    ∃ c : ℝ, g =ᵐ[volume] fun _ ↦ c := by
  obtain ⟨B, hB⟩ := hb
  have hi : Integrable g := Integrable.mono' (integrable_const B) hg.aestronglyMeasurable
    (Eventually.of_forall hB)
  exact ⟨_, (ae_eq_mean_iff_zero_mean_continuous_tests hi).mpr fun f ↦ h f f.continuous⟩

end MeasureTheory
