/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredSEQIR.Model

/-!
# Tests for the age-structured SEQIR model

The disease-free steady state and the disease-free solution (non-vacuity of `IsSteadyState` and
`IsSolution`), and the recovered fraction of the disease-free steady state; closed forms of the
profiles for `k₁ ≡ 1`; for constant mortality `μ = 1`, homogeneous mixing `k₁ ≡ 1`, `k₂ ≡ 12`
and unit rates, the values `𝓡₁ = 2`, `𝓡₂ = 2 / 3`, `R₀ = 8 / 3`, the functional
`F(h) = 8 / (3 (1 + h))`, an explicit endemic steady state at its root `h = 5 / 3 = μ (R₀ - 1)`,
and the hypotheses of `basic_reproduction_number` holding together.
-/

open MeasureTheory Set Filter Real

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSEQIR

open Domains.Biology.Epidemiology.AgeStructuredSEQIR

/-- Unit rates `μ₁ = q₁ = γ₁ = γ₂ = γ = 1`. -/
def unitRates : Rates := ⟨1, 1, 1, 1, 1⟩

/-! ### The disease-free state -/

/-- The disease-free state `s ≡ 1`, `e = q = i ≡ 0` is a steady state, for all rates and data
(non-vacuity of `IsSteadyState`). -/
theorem isSteadyState_diseaseFree (p : Rates) (U k₁ k₂ : ℝ → ℝ) :
    IsSteadyState p U k₁ k₂ (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  s_zero := rfl
  e_zero := rfl
  q_zero := rfl
  i_zero := rfl
  continuousWithinAt_s := continuousWithinAt_const
  continuousWithinAt_e := continuousWithinAt_const
  continuousWithinAt_q := continuousWithinAt_const
  continuousWithinAt_i := continuousWithinAt_const
  hasDerivAt_s a _ := by simpa [forceOfInfection] using hasDerivAt_const a (1 : ℝ)
  hasDerivAt_e a _ := by simpa [forceOfInfection] using hasDerivAt_const a (0 : ℝ)
  hasDerivAt_q a _ := by simpa using hasDerivAt_const a (0 : ℝ)
  hasDerivAt_i a _ := by simpa using hasDerivAt_const a (0 : ℝ)

/-- The disease-free state is a solution, for all rates and data (non-vacuity of
`IsSolution`). -/
theorem isSolution_diseaseFree (p : Rates) (U k₁ k₂ : ℝ → ℝ) :
    IsSolution p U k₁ k₂ (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  s_zero _ _ := rfl
  e_zero _ _ := rfl
  q_zero _ _ := rfl
  i_zero _ _ := rfl
  continuousWithinAt_s _ _ := continuousWithinAt_const
  continuousWithinAt_e _ _ := continuousWithinAt_const
  continuousWithinAt_q _ _ := continuousWithinAt_const
  continuousWithinAt_i _ _ := continuousWithinAt_const
  differentiableAt_age _ _ _ _ := by simp
  differentiableAt_time _ _ _ _ := by simp
  pde_s _ _ _ _ := by simp [forceOfInfection]
  pde_e _ _ _ _ := by simp [forceOfInfection]
  pde_q _ _ _ _ := by simp
  pde_i _ _ _ _ := by simp

/-- The Lyapunov functional vanishes on the disease-free state. -/
theorem lyapunovFunctional_diseaseFree (p : Rates) (U k₂ : ℝ → ℝ) (t : ℝ) :
    lyapunovFunctional p U k₂ (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) t = 0 := by
  simp [lyapunovFunctional]

/-- The recovered fraction `1 - s - e - q - i` of the disease-free steady state has derivative `0`
at every age `a > 0`, by `IsSteadyState.hasDerivAt_recovered`. -/
theorem recovered_diseaseFree (p : Rates) (U k₁ k₂ : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun a => 1 - (fun _ => (1 : ℝ)) a - (fun _ => (0 : ℝ)) a - (fun _ => (0 : ℝ)) a -
      (fun _ => (0 : ℝ)) a) 0 a := by
  simpa using ((isSteadyState_diseaseFree p U k₁ k₂).hasDerivAt_recovered).2 a ha

/-! ### Closed forms of the profiles -/

/-- With `k₁ ≡ 1`, `susceptibleProfile` is `e^{-h a}`. -/
theorem susceptibleProfile_one (h a : ℝ) :
    susceptibleProfile (fun _ => 1) h a = exp (-(h * a)) := by
  simp [susceptibleProfile, mul_comm]

/-- With `k₁ ≡ 1` and `h = 0`, `exposedProfile` is `(1 - e^{-(μ₁ + q₁) a}) / (μ₁ + q₁)` when
`μ₁ + q₁ ≠ 0`. -/
theorem exposedProfile_one (p : Rates) (hc : p.μ₁ + p.q₁ ≠ 0) (a : ℝ) :
    exposedProfile p (fun _ => 1) 0 a = (1 - exp (-((p.μ₁ + p.q₁) * a))) / (p.μ₁ + p.q₁) := by
  set c := p.μ₁ + p.q₁
  have h1 : exposedProfile p (fun _ => 1) 0 a = ∫ y in 0..a, exp (c * (y - a)) := by
    simp [exposedProfile, susceptibleProfile_zero, c]
  have hd : ∀ y ∈ uIcc 0 a, HasDerivAt (fun y => exp (c * (y - a)) / c) (exp (c * (y - a))) y := by
    intro y _
    have := (((hasDerivAt_id' y).sub_const a).const_mul c).exp.div_const c
    convert this using 1
    field_simp
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y => exp (c * (y - a))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, exp_zero, zero_sub]
  rw [div_sub_div_same, mul_neg]

/-! ### Constant mortality `μ = 1`, homogeneous mixing `k₂ ≡ 12`, unit rates -/

/-- With unit rates, `μ = 1` and `κ = 12`: `𝓡₁ = 2`, `𝓡₂ = 2 / 3`, `R₀ = 8 / 3`. -/
theorem reproduction_unitRates :
    directReproduction unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 1) (fun _ => 12) = 2 ∧
    quarantineReproduction unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 1)
      (fun _ => 12) = 2 / 3 ∧
    reproductionFunctional unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 1)
      (fun _ => 12) 0 = 8 / 3 := by
  obtain ⟨h1, h2, h3, -⟩ := reproduction_of_constant (p := unitRates) zero_le_one zero_le_one
    zero_le_one zero_le_one zero_le_one one_pos 12
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; norm_num [unitRates]
  · rw [h2]; norm_num [unitRates]
  · rw [h3]; norm_num [unitRates]

/-- With unit rates, `μ = 1` and `κ = 12`, `F(h) = 8 / (3 (1 + h))` for `h ≥ 0`, so
`F(5 / 3) = 1`. -/
theorem reproductionFunctional_unitRates {h : ℝ} (hh : 0 ≤ h) :
    reproductionFunctional unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 1) (fun _ => 12) h =
      8 / (3 * (1 + h)) := by
  rw [(reproductionFunctional_constant (p := unitRates) zero_le_one zero_le_one zero_le_one
    zero_le_one zero_le_one one_pos hh 12).2]
  have : (1 : ℝ) + h ≠ 0 := by linarith
  field_simp
  norm_num [unitRates]

/-- With unit rates, `μ = 1` and `κ = 12`, the profiles of the level `h = 5 / 3 = μ (R₀ - 1)`, the
root of `F(h) = 1`, form a steady state whose infectious fraction is nonnegative on `[0, ∞)` and
not identically zero there (an endemic steady state). -/
theorem endemic_unitRates :
    IsSteadyState unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 1) (fun _ => 12)
      (susceptibleProfile (fun _ => 1) (5 / 3))
      (fun a => 5 / 3 * exposedProfile unitRates (fun _ => 1) (5 / 3) a)
      (fun a => 5 / 3 * quarantinedProfile unitRates (fun _ => 1) (5 / 3) a)
      (fun a => 5 / 3 * infectiousProfile unitRates (fun _ => 1) (5 / 3) a) ∧
    (∀ a, 0 ≤ a → 0 ≤ 5 / 3 * infectiousProfile unitRates (fun _ => 1) (5 / 3) a) ∧
    ∃ a, 0 ≤ a ∧ 5 / 3 * infectiousProfile unitRates (fun _ => 1) (5 / 3) a ≠ 0 := by
  have hF : reproductionFunctional unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 1)
      (fun _ => 12) (5 / 3) = 1 := by
    rw [reproductionFunctional_unitRates (by norm_num)]
    norm_num
  refine (isSteadyState_endemic_iff (p := unitRates) zero_le_one zero_le_one zero_le_one
    continuous_const (fun _ _ => zero_le_one) (fun _ _ => by norm_num)
    (fun _ _ => by positivity)).2 ⟨5 / 3, by norm_num, hF, fun a _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The hypotheses of `basic_reproduction_number` hold together, for unit rates,
`U(a) = e^{-a}`, `k₁ ≡ 1` and `k₂ ≡ 12`. -/
theorem hypotheses_unitRates :
    IntegrableOn (fun x => (fun _ => (12 : ℝ)) x * (fun a => 1 * exp (-(1 * a))) x) (Ioi 0) ∧
    IntegrableOn (lyapunovWeight₃ unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 12))
      (Ioi 0) ∧
    IntegrableOn (fun b => (fun _ => (12 : ℝ)) b * (fun a => 1 * exp (-(1 * a))) b *
      infectiousProfile unitRates (fun _ => 1) 0 b) (Ioi 0) := by
  have hU : IntegrableOn (fun a => (1 : ℝ) * exp (-(1 * a))) (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0)
      (fun x _ => by ring_nf) measurableSet_Ioi
  have hk₂U : IntegrableOn (fun x => (12 : ℝ) * (1 * exp (-(1 * x)))) (Ioi 0) := hU.const_mul 12
  refine ⟨hk₂U, integrableOn_lyapunovWeight₃_of_pos (p := unitRates) one_pos continuous_const
    (by fun_prop) (fun _ _ => by norm_num) (fun _ _ => by positivity) hk₂U, ?_⟩
  exact (reproductionFunctional_constant (p := unitRates) zero_le_one zero_le_one zero_le_one
    zero_le_one zero_le_one one_pos le_rfl 12).1

end DomainsTest.Biology.Epidemiology.AgeStructuredSEQIR
