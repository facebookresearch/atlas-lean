/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AgeOfInfectionFinalSize
import Domains.Biology.Epidemiology.EarlyEpidemicFinalSize

/-!
# Tests of the age-of-infection final-size relation

Recover the reproduction number from a strict susceptible drop, identify the supercritical
final size when the reproduction number is two, and exclude a strict drop when it is one half.
These corollaries use positive antitone solutions with continuous integrable derivative,
an integrable nonnegative infectiousness kernel, and positive limits at both ends of time.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.AgeOfInfectionFinalSize

open MeasureTheory Filter Set
open scoped Topology
open WantedExt.Biology.Epidemiology.AgeOfInfectionFinalSizeWanted
open MathlibExt.Biology.Epidemiology.EarlyEpidemicFinalSize

example (N : ℝ) (A S : ℝ → ℝ) (hN : 0 < N)
    (hA_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ A τ) (hA : IntegrableOn A (Ioi 0))
    (hsol : IsSolution N A S) (hS_pos : ∀ t, 0 < S t)
    (hS_anti : Antitone S) (hS_deriv : Continuous (deriv S))
    (hS_int : Integrable (deriv S))
    {S₀ Sinf : ℝ} (hS₀ : Tendsto S atBot (𝓝 S₀)) (hS₀pos : 0 < S₀)
    (hS : Tendsto S atTop (𝓝 Sinf)) (hSinf : 0 < Sinf) (hdrop : Sinf < S₀) :
    R0 A = N * Real.log (S₀ / Sinf) / (S₀ - Sinf) := by
  have hi := (final_size_relation N A S hN hA_nonneg hA hsol hS_pos hS_anti hS_deriv hS_int
    hS₀ hS₀pos hS hSinf).1
  have hd : S₀ - Sinf ≠ 0 := (sub_pos.mpr hdrop).ne'
  rw [hi]
  field_simp

example (N : ℝ) (A S : ℝ → ℝ) (hN : 0 < N)
    (hA_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ A τ) (hA : IntegrableOn A (Ioi 0))
    (hsol : IsSolution N A S) (hS_pos : ∀ t, 0 < S t)
    (hS_anti : Antitone S) (hS_deriv : Continuous (deriv S))
    (hS_int : Integrable (deriv S))
    {Sinf : ℝ} (hS₀ : Tendsto S atBot (𝓝 N))
    (hS : Tendsto S atTop (𝓝 Sinf)) (hSinf : 0 < Sinf)
    (hdrop : Sinf < N) (hR : R0 A = 2) :
    Sinf = N * (1 - finalSizeRoot 2) ∧
      (∃! Z : ℝ, 0 < Z ∧ Z < 1 ∧ 1 - Z = Real.exp (-(2 * Z))) := by
  have h := (final_size_relation N A S hN hA_nonneg hA hsol hS_pos hS_anti hS_deriv hS_int
    hS₀ hN hS hSinf).2 rfl
  have hZ : 0 < 1 - Sinf / N := sub_pos.mpr ((div_lt_one hN).mpr hdrop)
  have heq : 1 - (1 - Sinf / N) = Real.exp (-(2 * (1 - Sinf / N))) := by
    simpa only [hR] using h.1
  have hroot := eq_finalSizeRoot (by norm_num : (1 : ℝ) < 2) hZ heq
  refine ⟨?_, ?_⟩
  · rw [← hroot]
    field_simp
    ring
  · have hex := h.2.mpr (by rw [hR]; norm_num)
    simpa only [hR] using hex

example (N : ℝ) (A S : ℝ → ℝ) (hN : 0 < N)
    (hA_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ A τ) (hA : IntegrableOn A (Ioi 0))
    (hsol : IsSolution N A S) (hS_pos : ∀ t, 0 < S t)
    (hS_anti : Antitone S) (hS_deriv : Continuous (deriv S))
    (hS_int : Integrable (deriv S))
    {Sinf : ℝ} (hS₀ : Tendsto S atBot (𝓝 N))
    (hS : Tendsto S atTop (𝓝 Sinf)) (hSinf : 0 < Sinf)
    (hdrop : Sinf < N) (hR : R0 A = 1 / 2) : False := by
  have h := (final_size_relation N A S hN hA_nonneg hA hsol hS_pos hS_anti hS_deriv hS_int
    hS₀ hN hS hSinf).2 rfl
  have hZ : 0 < 1 - Sinf / N := sub_pos.mpr ((div_lt_one hN).mpr hdrop)
  have hZlt : 1 - Sinf / N < 1 := by linarith [div_pos hSinf hN]
  have hex : ∃! Z, 0 < Z ∧ Z < 1 ∧ 1 - Z = Real.exp (-(R0 A * Z)) := by
    refine ⟨1 - Sinf / N, ⟨hZ, hZlt, h.1⟩, fun Z hZ' => ?_⟩
    apply eq_of_finalSizeGap_eq_zero (R := R0 A) (by rw [hR]; norm_num) hZ'.1 hZ
    · unfold finalSizeGap
      linarith [hZ'.2.2]
    · unfold finalSizeGap
      linarith [h.1]
  have ht := h.2.mp hex
  rw [hR] at ht
  norm_num at ht

end DomainsTest.Biology.Epidemiology.AgeOfInfectionFinalSize
