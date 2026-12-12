/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.SpeedOfSoundIdealGas

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tests for the ideal-gas sound speed

Concrete backgrounds have heat-capacity ratio two, adiabatic speed two and
isothermal speed `√2`. Polynomial waves test the wave equation, point normalisation
and a nonzero impedance offset; an exponential wave tests vanishing ahead.
The examples also exercise pressure independence and both counterexamples from
`PhyslibExt.Physics.speedOfSound_idealGas`.

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, New Millennium Edition (Basic Books, 2010), Sections 47-3–47-5,
https://www.feynmanlectures.caltech.edu/I_47.html.
-/

@[expose] public section

open Filter Topology

namespace PhyslibExtTest.Chemistry.SpeedOfSoundIdealGas

private lemma speed : Real.sqrt (Chemistry.Thermodynamics.heatCapacityRatio 2 1 * 2 / 1) = 2 := by
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 2)).2
  norm_num [Chemistry.Thermodynamics.heatCapacityRatio]
private lemma time_deriv (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (t x : ℝ) :
    deriv (fun s => F (x - 2 * s)) t = deriv F (x - 2 * t) * (-2) := by
  have hin : HasDerivAt (fun s : ℝ => x - 2 * s) (-2) t := by
    simpa [id] using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub x
  have hout : HasDerivAt F (deriv F (x - 2 * t)) (x - 2 * t) :=
    (hF.differentiable one_ne_zero _).hasDerivAt
  simpa only [Function.comp_def] using
    (hout.comp (𝕜 := ℝ) (𝕜' := ℝ) t hin).deriv
private lemma space_deriv (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (t x : ℝ) :
    deriv (fun y => F (y - 2 * t)) x = deriv F (x - 2 * t) := by
  have hin : HasDerivAt (fun y : ℝ => y - 2 * t) 1 x := by
    simpa only [id] using (hasDerivAt_id x).sub_const (2 * t)
  have hout : HasDerivAt F (deriv F (x - 2 * t)) (x - 2 * t) :=
    (hF.differentiable one_ne_zero _).hasDerivAt
  simpa only [Function.comp_def, mul_one] using
    (hout.comp (𝕜 := ℝ) (𝕜' := ℝ) x hin).deriv
private abbrev gas (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (k : ℝ) :=
  PhyslibExt.Physics.speedOfSound_idealGas 2 1 2 1 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Chemistry.Thermodynamics.heatCapacityRatio])
    (by norm_num [Chemistry.Thermodynamics.idealGasP])
    (fun t x => (F (x - 2 * t) + k) / 4)
    (fun t x => F (x - 2 * t) + k)
    (fun t x => F (x - 2 * t) / 2)
    (by
      intro t x
      simp only [deriv_div_const, deriv_add_const, time_deriv F hF, space_deriv F hF]
      ring)
    (by
      intro t x
      simp only [deriv_div_const, deriv_add_const, time_deriv F hF, space_deriv F hF]
      ring)
    (by
      intro t x
      norm_num [Chemistry.Thermodynamics.heatCapacityRatio]
      ring)

example : (0 : ℝ) < 2 ∧ Real.sqrt 2 < 2 := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have hs := h.1.1
  have hi := h.2.2.2.2.1.2.2
  simp only [div_one] at hi
  exact ⟨hs, hi⟩

example : ∀ t x : ℝ,
    deriv (deriv (fun s => (x - 2 * s) ^ 2)) t =
      4 * deriv (deriv (fun y => (y - 2 * t) ^ 2)) x := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have hw := h.2.1 ⟨by fun_prop, by fun_prop, by fun_prop⟩
    (fun t x => (x - 2 * t) ^ 2) (Or.inr (Or.inl rfl))
  norm_num [Chemistry.Thermodynamics.heatCapacityRatio] at hw
  exact hw

example : ∀ t x : ℝ,
    deriv (deriv (fun s => (x - 2 * s) ^ 2 / 4)) t =
      4 * deriv (deriv (fun y => (y - 2 * t) ^ 2 / 4)) x := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have hw := h.2.1 ⟨by fun_prop, by fun_prop, by fun_prop⟩
    (fun t x => (x - 2 * t) ^ 2 / 4) (Or.inl rfl)
  norm_num [Chemistry.Thermodynamics.heatCapacityRatio] at hw
  exact hw

example : ∀ t x : ℝ,
    deriv (deriv (fun s => (x - 2 * s) ^ 2 / 2)) t =
      4 * deriv (deriv (fun y => (y - 2 * t) ^ 2 / 2)) x := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have hw := h.2.1 ⟨by fun_prop, by fun_prop, by fun_prop⟩
    (fun t x => (x - 2 * t) ^ 2 / 2) (Or.inr (Or.inr rfl))
  norm_num [Chemistry.Thermodynamics.heatCapacityRatio] at hw
  exact hw

example : ∀ t x : ℝ, (x - 2 * t) ^ 2 = 2 * ((x - 2 * t) ^ 2 / 2) := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have ht := h.2.2.1 (fun ξ => ξ ^ 2) (fun ξ => ξ ^ 2 / 2)
    (by fun_prop) (by fun_prop)
  exact (ht (fun _ _ => rfl) (fun _ _ => rfl)).2.1 ⟨0, by norm_num⟩

example : ∃ k : ℝ, k ≠ 0 ∧ ∀ t x : ℝ,
    ((x - 2 * t) ^ 2 + 1) - 2 * ((x - 2 * t) ^ 2 / 2) = k := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 1
  simp only [speed, one_mul] at h
  have ht := h.2.2.1 (fun ξ => ξ ^ 2 + 1) (fun ξ => ξ ^ 2 / 2)
    (by fun_prop) (by fun_prop)
  obtain ⟨k, hk, hf⟩ := (ht (fun _ _ => rfl) (fun _ _ => rfl)).1
  refine ⟨k, ?_, hf⟩
  have hzero := hk 0
  norm_num at hzero
  linarith

example : ∀ t x : ℝ, Real.exp (-(x - 2 * t)) =
    2 * (Real.exp (-(x - 2 * t)) / 2) := by
  have h := gas (fun ξ => Real.exp (-ξ)) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have ht := h.2.2.1 (fun ξ => Real.exp (-ξ)) (fun ξ => Real.exp (-ξ) / 2)
    (by fun_prop) (by fun_prop)
  have hlim : Tendsto (fun ξ : ℝ => Real.exp (-ξ)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hulim : Tendsto (fun ξ : ℝ => Real.exp (-ξ) / 2) atTop (𝓝 0) := by
    simpa using hlim.div_const 2
  exact (ht (fun _ _ => rfl) (fun _ _ => rfl)).2.2 hlim hulim

example : Real.sqrt ((2 : ℝ) * 6 / 3) = 2 := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have hind := h.2.2.2.1 6 3 (by norm_num) (by norm_num)
    (by norm_num [Chemistry.Thermodynamics.idealGasP])
  simpa only [Chemistry.Thermodynamics.heatCapacityRatio, div_one] using hind

example : ∀ t x : ℝ,
    deriv (deriv (fun s => 2 * x ^ 2 + 4 * s ^ 2)) t =
      Real.sqrt 2 ^ 2 * deriv (deriv (fun y => 2 * y ^ 2 + 4 * t ^ 2)) x := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have hi := h.2.2.2.2.2.1
    (fun t x => x ^ 2 + 2 * t ^ 2)
    (fun t x => 2 * x ^ 2 + 4 * t ^ 2)
    (fun t x => -4 * x * t)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (by intro t x; simp; ring)
    (by intro t x; simp; ring)
    (by intro t x; ring)
    (fun t x => 2 * x ^ 2 + 4 * t ^ 2) (Or.inr (Or.inl rfl))
  simpa only [div_one] using hi

example : ∀ t x : ℝ,
    deriv (deriv (fun s => x ^ 2 + 2 * s ^ 2)) t =
      Real.sqrt 2 ^ 2 * deriv (deriv (fun y => y ^ 2 + 2 * t ^ 2)) x := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have hi := h.2.2.2.2.2.1
    (fun t x => x ^ 2 + 2 * t ^ 2)
    (fun t x => 2 * x ^ 2 + 4 * t ^ 2)
    (fun t x => -4 * x * t)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (by intro t x; simp; ring)
    (by intro t x; simp; ring)
    (by intro t x; ring)
    (fun t x => x ^ 2 + 2 * t ^ 2) (Or.inl rfl)
  simpa only [div_one] using hi

example : ∀ t x : ℝ,
    deriv (deriv (fun s => -4 * x * s)) t =
      Real.sqrt 2 ^ 2 * deriv (deriv (fun y => -4 * y * t)) x := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have hi := h.2.2.2.2.2.1
    (fun t x => x ^ 2 + 2 * t ^ 2)
    (fun t x => 2 * x ^ 2 + 4 * t ^ 2)
    (fun t x => -4 * x * t)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (by intro t x; simp; ring)
    (by intro t x; simp; ring)
    (by intro t x; ring)
    (fun t x => -4 * x * t) (Or.inr (Or.inr rfl))
  simpa only [div_one] using hi

example : ∀ t x : ℝ,
    deriv (deriv (fun s => -6 * x ^ 2 * s - 4 * s ^ 3)) t =
      Real.sqrt 2 ^ 2 * deriv (deriv (fun y => -6 * y ^ 2 * t - 4 * t ^ 3)) x := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  have hi := h.2.2.2.2.2.1
    (fun t x => x ^ 3 + 6 * x * t ^ 2)
    (fun t x => 2 * x ^ 3 + 12 * x * t ^ 2)
    (fun t x => -6 * x ^ 2 * t - 4 * t ^ 3)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (by intro t x; simp (disch := fun_prop); ring)
    (by intro t x; simp (disch := fun_prop); ring)
    (by intro t x; ring)
    (fun t x => -6 * x ^ 2 * t - 4 * t ^ 3) (Or.inr (Or.inr rfl))
  simpa only [div_one] using hi

example : ∃ a : ℝ, a ≠ 0 ∧ ∀ _ _ : ℝ, a ≠ 1 * 2 * (0 : ℝ) := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  obtain ⟨a, ha, hoff⟩ := h.2.2.2.2.2.2.1
  refine ⟨a, ha, ?_⟩
  have hf := hoff.2.2.2.2.2
  simpa only [one_mul] using hf

example : ∃ P Q : ℝ → ℝ,
    (∃ ξ η : ℝ, P ξ ≠ P η) ∧ (∃ ξ η : ℝ, Q ξ ≠ Q η) ∧
    ∃ t x : ℝ, P (x - 2 * t) + Q (x + 2 * t) ≠
      2 * ((P (x - 2 * t) - Q (x + 2 * t)) / 2) := by
  have h := gas (fun ξ => ξ ^ 2) (by fun_prop) 0
  simp only [speed, one_mul, add_zero] at h
  obtain ⟨P, Q, hP, hQ, hnP, hnQ, hboth⟩ := h.2.2.2.2.2.2.2
  have hf := hboth.2.2.2.2
  exact ⟨P, Q, hnP, hnQ, hf⟩

end PhyslibExtTest.Chemistry.SpeedOfSoundIdealGas
