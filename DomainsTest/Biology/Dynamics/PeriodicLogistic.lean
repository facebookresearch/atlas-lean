/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.PeriodicLogistic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Tests for the periodic logistic equation

The examples in `DomainsTest.Biology.Dynamics.PeriodicLogistic` use period one. For the nonconstant
growth rate `1 + sin (2πt)`, they check a nonconstant positive periodic orbit, its integral
formula, attraction of positive forward solutions and time average one. They also check
extinction for the nonconstant zero-mean growth rate `sin (2πt)`, and retain explicit
nonconstant forward trajectories for constant growth rates two, minus one and zero.
-/

@[expose] public section

namespace DomainsTest.Biology.Dynamics.PeriodicLogistic

open Filter Set
open scoped Topology
open WantedExt.Biology.PeriodicLogisticWanted

private theorem sine_periodic :
    Function.Periodic (fun t : ℝ => Real.sin (2 * Real.pi * t)) 1 := by
  intro t
  dsimp
  rw [mul_add, mul_one, Real.sin_add_two_pi]

private theorem sine_integral : (∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t)) = 0 := by
  have hsym : (fun t : ℝ => Real.sin (2 * Real.pi * (1 - t))) =
      (fun t => -Real.sin (2 * Real.pi * t)) := by
    funext t
    rw [mul_sub, mul_one, Real.sin_sub]
    simp
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ => Real.sin (2 * Real.pi * t)) 1
  rw [hsym] at h
  simp only [intervalIntegral.integral_neg, sub_zero, sub_self] at h
  linarith

example : ∃ r : ℝ → ℝ,
    (∀ t, 0 < r t) ∧
    Function.Periodic r 1 ∧
    (¬ ∃ c : ℝ, r = fun _ => c) ∧
    (∀ t, r t = (1 - Real.exp (-1)) /
      (∫ s in t..(t + 1), Real.exp (-(∫ θ in s..(t + 1),
        1 + Real.sin (2 * Real.pi * θ))))) ∧
    (∀ ρ : ℝ → ℝ, IsForwardSolution (fun t => 1 + Real.sin (2 * Real.pi * t)) ρ →
      0 < ρ 0 → Tendsto (fun t => |ρ t - r t|) atTop (𝓝 (0 : ℝ))) ∧
    (∫ t in (0 : ℝ)..1, r t) = 1 := by
  have hs : Continuous (fun t : ℝ => Real.sin (2 * Real.pi * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have ha : Continuous (fun t : ℝ => 1 + Real.sin (2 * Real.pi * t)) :=
    continuous_const.add hs
  have hp : Function.Periodic (fun t : ℝ => 1 + Real.sin (2 * Real.pi * t)) 1 := by
    intro t
    simp only [sine_periodic t]
  have hi : (∫ t in (0 : ℝ)..1, 1 + Real.sin (2 * Real.pi * t)) = 1 := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
      (hs.intervalIntegrable 0 1), sine_integral]
    norm_num
  have hmean : 0 < (1 / (1 : ℝ)) * (∫ t in (0 : ℝ)..1,
      1 + Real.sin (2 * Real.pi * t)) := by
    rw [hi]
    norm_num
  obtain ⟨r, hpos, hper, hd, hformula, _, hattr, havg⟩ :=
    (periodic_logistic (fun t => 1 + Real.sin (2 * Real.pi * t)) 1
      (by norm_num) ha hp).1 hmean
  refine ⟨r, hpos, hper, ?_, ?_, hattr, ?_⟩
  · rintro ⟨c, hc⟩
    rw [hc] at hd hpos
    have h0 : c * (1 - c) = 0 := by
      simpa only [mul_zero, Real.sin_zero, add_zero] using
        (hd 0).unique (hasDerivAt_const 0 c)
    have hquarter := (hd (1 / 4)).unique (hasDerivAt_const (1 / 4) c)
    have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two] at hquarter
    change c * (1 + 1 - c) = 0 at hquarter
    have hcpos : 0 < c := hpos 0
    nlinarith
  · intro t
    simpa only [hi] using hformula t
  · simpa only [hi, one_div_one, one_mul] using havg

example (ρ : ℝ → ℝ)
    (hρ : IsForwardSolution (fun t => Real.sin (2 * Real.pi * t)) ρ)
    (hnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ ρ t) :
    Tendsto ρ atTop (𝓝 (0 : ℝ)) := by
  have ha : Continuous (fun t : ℝ => Real.sin (2 * Real.pi * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hmean : (1 / (1 : ℝ)) * (∫ t in (0 : ℝ)..1,
      Real.sin (2 * Real.pi * t)) ≤ 0 := by
    rw [sine_integral]
    norm_num
  exact (periodic_logistic (fun t => Real.sin (2 * Real.pi * t)) 1
    (by norm_num) ha sine_periodic).2 hmean ρ hρ hnonneg

example : ∃ r : ℝ → ℝ,
    (∀ t, r t = 2) ∧
    Tendsto (fun t : ℝ => |2 / (1 + Real.exp (-(2 * t))) - r t|) atTop (𝓝 (0 : ℝ)) ∧
    (∫ t in (0 : ℝ)..1, r t) = 2 := by
  have hp : Function.Periodic (fun _ : ℝ => (2 : ℝ)) 1 := fun _ => rfl
  have hmean : 0 < (1 / (1 : ℝ)) * (∫ t in (0 : ℝ)..1, (2 : ℝ)) := by norm_num
  obtain ⟨r, _, _, _, _, hu, hattr, havg⟩ :=
    (periodic_logistic (fun _ => 2) 1 (by norm_num) continuous_const hp).1 hmean
  have heq : (fun _ : ℝ => (2 : ℝ)) = r := by
    apply hu (fun _ => 2) (fun _ => by norm_num) hp
    intro t
    simpa using hasDerivAt_const t (2 : ℝ)
  have hd : IsForwardSolution (fun _ => 2) (fun t => 2 / (1 + Real.exp (-(2 * t)))) := by
    intro t ht
    change 0 ≤ t at ht
    have hden : 1 + Real.exp (-(2 * t)) ≠ 0 := (add_pos (by norm_num) (Real.exp_pos _)).ne'
    have he : HasDerivAt (fun s => Real.exp (-(2 * s)))
        (Real.exp (-(2 * t)) * (-2)) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).neg.exp
    apply HasDerivAt.hasDerivWithinAt
    refine ((hasDerivAt_const t (2 : ℝ)).div (he.const_add 1) hden).congr_deriv ?_
    field_simp [hden]
    ring
  have h0 : 0 < 2 / (1 + Real.exp (-(2 * (0 : ℝ)))) := by norm_num
  refine ⟨r, ?_, hattr _ hd h0, ?_⟩
  · intro t
    exact congrFun heq.symm t
  · simpa using havg

example : Tendsto (fun t : ℝ => Real.exp (-t) / (2 - Real.exp (-t))) atTop
    (𝓝 (0 : ℝ)) := by
  have hp : Function.Periodic (fun _ : ℝ => (-1 : ℝ)) 1 := fun _ => rfl
  have hmean : (1 / (1 : ℝ)) * (∫ t in (0 : ℝ)..1, (-1 : ℝ)) ≤ 0 := by norm_num
  apply (periodic_logistic (fun _ => -1) 1 (by norm_num) continuous_const hp).2 hmean
  · intro t ht
    change 0 ≤ t at ht
    have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have hden : 2 - Real.exp (-t) ≠ 0 := (by linarith : 0 < 2 - Real.exp (-t)).ne'
    have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    apply HasDerivAt.hasDerivWithinAt
    refine (he.div ((hasDerivAt_const t (2 : ℝ)).sub he) hden).congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp [hden]
    ring
  · intro t ht
    change 0 ≤ t at ht
    have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    exact (div_pos (Real.exp_pos _) (by linarith)).le

example : Tendsto (fun t : ℝ => 1 / (1 + t)) atTop (𝓝 (0 : ℝ)) := by
  have hp : Function.Periodic (fun _ : ℝ => (0 : ℝ)) 1 := fun _ => rfl
  have hmean : (1 / (1 : ℝ)) * (∫ t in (0 : ℝ)..1, (0 : ℝ)) ≤ 0 := by norm_num
  apply (periodic_logistic (fun _ => 0) 1 (by norm_num) continuous_const hp).2 hmean
  · intro t ht
    change 0 ≤ t at ht
    have hden : 1 + t ≠ 0 := (by linarith : 0 < 1 + t).ne'
    apply HasDerivAt.hasDerivWithinAt
    refine ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_add 1) hden).congr_deriv ?_
    simp only [id_eq]
    field_simp [hden]
  · intro t ht
    change 0 ≤ t at ht
    exact (one_div_pos.mpr (by linarith : 0 < 1 + t)).le

end DomainsTest.Biology.Dynamics.PeriodicLogistic
