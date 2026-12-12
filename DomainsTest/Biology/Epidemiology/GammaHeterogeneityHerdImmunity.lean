/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.GammaHeterogeneityHerdImmunity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic.NormNum

/-! Tests of the herd immunity threshold under a gamma trait law: the moments at `Λ = 0` (the
trait law has total mass `1` and mean `1`), the closed forms for `ν = 1` (an exponential trait
law, `S = 1 / (1 + Λ)`, `S̄ = S²`), the thresholds `1 - R₀^{-1/2} = 1/2` and
`1 - R₀^{-1/3}` for `ν = 1` and `R₀ = 4` against the homogeneous `3/4`, and the main theorem
applied to the constant force of infection `λ = 1`, whose trait solution is `e^{-x t}`; and the
closed susceptibility model on an epidemic with `β = 1`, `δ = γ = 0`, an infected profile equal
to `q` (`i = 1`), `s = e^{-x t}` and `e = 1 - e^{-x t}`, where `Ṡ = -S^{1 + ν²}`. -/

open MeasureTheory ProbabilityTheory Real Set
open Domains.Biology.Epidemiology.GammaHeterogeneityHerdImmunity

namespace DomainsTest.Biology.Epidemiology.GammaHeterogeneityHerdImmunity

-- The trait solution `e^{-x t}` for the constant force of infection `λ = 1`.
theorem hasDerivAt_trait (x t : ℝ) :
    HasDerivAt (fun τ => exp (-(τ * x))) (-((fun _ : ℝ => (1 : ℝ)) t * x * exp (-(t * x)))) t := by
  have h : HasDerivAt (fun τ : ℝ => -(τ * x)) (-x) t := (hasDerivAt_mul_const x).neg
  convert h.exp using 1
  ring

-- At `Λ = 0`, the susceptible fraction is the whole population and `S̄` is the mean trait `1`.
example (ν : ℝ) (hν : ν ≠ 0) : susceptible ν 0 = 1 ∧ susceptibleMean ν 0 = 1 := by
  obtain ⟨h1, h2, -⟩ := susceptible_moments hν (by simp : (0 : ℝ) < 1 + ν ^ 2 * 0)
  simp [h1, h2]

-- For `ν = 1` the trait law is exponential: `S = 1 / (1 + Λ)` and `S̄ = S²`.
example (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    susceptible 1 Λ = (1 + Λ)⁻¹ ∧ susceptibleMean 1 Λ = susceptible 1 Λ ^ (2 : ℝ) := by
  obtain ⟨h1, -, -, h4, -⟩ :=
    susceptible_moments one_ne_zero (by linarith : (0 : ℝ) < 1 + 1 ^ 2 * Λ)
  refine ⟨?_, ?_⟩
  · rw [h1]
    simp [rpow_neg_one]
  · rw [h4]
    norm_num

-- `ν = 1`, `R₀ = 4`: the susceptibility threshold `1 - 4^{-1/2} = 1/2` is below `1 - 1/4`.
example : (1 : ℝ) - (4 : ℝ) ^ (-(1 + (1 : ℝ) ^ 2)⁻¹) = 1 / 2 := by
  rw [show -(1 + (1 : ℝ) ^ 2)⁻¹ = -(1 / 2) by norm_num, rpow_neg (by norm_num),
    show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
  norm_num

-- The thresholds for `ν = 1` and `R₀ = 4` lie below the homogeneous value `3/4`.
example : (1 : ℝ) - (4 : ℝ) ^ (-(1 + (1 : ℝ) ^ 2)⁻¹) < 1 - (4 : ℝ)⁻¹ ∧
    (1 : ℝ) - (4 : ℝ) ^ (-(1 + 2 * (1 : ℝ) ^ 2)⁻¹) < 1 - (4 : ℝ)⁻¹ := by
  have h := (herd_immunity_threshold_gamma (ν := 1) one_pos (lam := fun _ => 1) continuous_const
    (fun _ _ => zero_le_one) (s := fun x t => exp (-(t * x))) (fun x => by simp)
    (fun x t _ => hasDerivAt_trait x t)).2.2.2.2 4 (by norm_num)
  exact ⟨h.1, h.2.1⟩

-- The main theorem for the constant force `λ = 1`: the trait solution is `e^{-x t}` and
-- `S̄ = S^{1 + ν²}` at every `t ≥ 0`.
example (ν : ℝ) (hν : 0 < ν) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x, x * exp (-(t * x)) ∂traitLaw ν = (∫ x, exp (-(t * x)) ∂traitLaw ν) ^ (1 + ν ^ 2) := by
  have h := (herd_immunity_threshold_gamma hν (lam := fun _ => 1) continuous_const
    (fun _ _ => zero_le_one) (s := fun x t => exp (-(t * x))) (fun x => by simp)
    (fun x t _ => hasDerivAt_trait x t)).2.1 t ht
  exact h.2.2.1

-- A nontrivial instance of the closed susceptibility model: `β = 1`, `δ = γ = 0`, `i = 1`,
-- `r = 0`, `s = e^{-x t}`, `e = 1 - e^{-x t}`; the force of infection is `λ = 1`.
example (ν : ℝ) (hν : 0 < ν) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ x, exp (-(τ * x)) ∂traitLaw ν)
      (-(1 * (∫ _x, (1 : ℝ) ∂traitLaw ν) * (∫ x, exp (-(t * x)) ∂traitLaw ν) ^ (1 + ν ^ 2))) t := by
  have hP : IsProbabilityMeasure (traitLaw ν) :=
    isProbabilityMeasure_gammaMeasureOfMoments one_pos (by positivity)
  refine (susceptibility_model_closed (δ := 0) (γ := 0) (C := 1) hν zero_le_one
    (lam := fun _ => 1) continuous_const (s := fun x t => exp (-(t * x)))
    (e := fun x t => 1 - exp (-(t * x))) (i := fun _ _ => 1) (r := fun _ _ => 0)
    (fun t _ => by simp) (fun x => by simp) (fun x t _ => hasDerivAt_trait x t)
    (fun x t _ => ?_) (fun x t _ => by simpa using hasDerivAt_const t (1 : ℝ))
    (fun x t _ => by simpa using hasDerivAt_const t (0 : ℝ))
    (fun t _ => ⟨(by fun_prop : Continuous fun x : ℝ => 1 - exp (-(t * x))).aestronglyMeasurable,
      aestronglyMeasurable_const, aestronglyMeasurable_const⟩)
    (fun x hx t ht => ⟨?_, zero_le_one, le_rfl, by simp⟩) ht).1
  · have := (hasDerivAt_trait x t).const_sub 1
    convert this using 1
    ring
  · have h1 : 0 < exp (-(t * x)) := exp_pos _
    have h2 : exp (-(t * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    rw [abs_of_nonneg (by linarith)]
    linarith

end DomainsTest.Biology.Epidemiology.GammaHeterogeneityHerdImmunity
