/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.MidpointTangent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Linarith

open Set Real Filter PlaneCurve
open scoped Topology NNReal
open MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz

-- Jiří Lebl, Basic Analysis I, v6.3, §4.2, Exercise 4.2.3, p. 169: a differentiable real
-- function with bounded derivative is Lipschitz. A bound for the derivative norm works.
example {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h : BddAbove (range fun x => ‖deriv f x‖₊)) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, lipschitzWith_of_nnNorm_deriv_le hf (fun t => hK ⟨t, rfl⟩)⟩

private noncomputable def heading (θ : ℝ → ℝ) (t : ℝ) : Plane := !₂[cos (θ t), sin (θ t)]

private noncomputable def path (θ : ℝ → ℝ) (t : ℝ) : Plane := ∫ u in (0 : ℝ)..t, heading θ u

private lemma path_data {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ) :
    ContDiff ℝ 3 (path θ) ∧ velocity (path θ) = heading θ ∧ ∀ t, ‖velocity (path θ) t‖ = 1 := by
  have hv : ContDiff ℝ 2 (heading θ) := by
    apply (contDiff_piLp 2).mpr; intro j; fin_cases j <;> simp [heading] <;> fun_prop
  have hd (t : ℝ) : HasDerivAt (path θ) (heading θ t) t :=
    (hv.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have e : deriv (path θ) = heading θ := funext fun t => (hd t).deriv
  refine ⟨contDiff_succ_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, by norm_num, e ▸ hv⟩,
    e, fun t => ?_⟩
  rw [velocity, e, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [heading, cos_sq_add_sin_sq]

-- At zero turn the signed chord factor is twice the half-width, even for a negative width.
example (t h : ℝ) : path (fun _ => 0) (t+h) - path (fun _ => 0) (t-h) =
    (2*h) • (!₂[1, 0] : Plane) := by
  obtain ⟨hg, hv, -⟩ := path_data (θ := fun _ => 0) contDiff_const
  have H := centered_chord_of_uniform_turn (hg.differentiable (by norm_num)) (k := 0) (b := 0)
    (fun t => by simp [hv, heading]) t h
  simpa [hv, heading] using H

-- A clockwise circle of radius 1/2: a half-width π/4 spans a diameter of length one.
example (t : ℝ) : let γ := path (fun s => -2*s)
    γ (t+π/4) - γ (t-π/4) = velocity γ t ∧
      ∀ s, ∀ᶠ h in 𝓝 0, det2 (velocity γ s) (γ (s+h) - γ (s-h)) = 0 := by
  intro γ
  obtain ⟨hg, hv, hu⟩ := path_data (θ := fun s => -2*s) (by fun_prop)
  have e (s : ℝ) : velocity γ s = !₂[cos (-2*s+0), sin (-2*s+0)] := by
    simpa only [γ, heading, add_zero] using congrFun hv s
  refine ⟨?_, (local_midpoint_tangent_iff_uniform_turn hg hu).mpr ⟨-2, 0, e⟩⟩
  have H := centered_chord_of_uniform_turn (hg.differentiable (by norm_num)) e t (π/4)
  rw [show (-2:ℝ)*(π/4) = -(π/2) by ring] at H
  simpa [γ] using H

-- A curve of unit speed whose tangent angle is t² cannot have the local chord property
-- everywhere. Continuous angle lifts may differ by a constant multiple of 2π, not by t²−kt.
example : let γ := path (fun s => s^2)
    ¬ ∀ t, ∀ᶠ h in 𝓝 0, det2 (velocity γ t) (γ (t+h) - γ (t-h)) = 0 := by
  intro γ H
  obtain ⟨hg, hv, hu⟩ := path_data (θ := fun s => s^2) (by fun_prop)
  obtain ⟨k,b,e⟩ := (local_midpoint_tangent_iff_uniform_turn hg hu).mp H
  have A : IsContinuousTangentAngle γ (fun s => s^2) := ⟨by fun_prop, fun t => by
    rw [hu, one_smul]; exact congrFun hv t⟩
  have B : IsContinuousTangentAngle γ (fun s => k*s+b) := ⟨by fun_prop, fun t => by
    rw [hu, one_smul]; exact e t⟩
  have hunit (t : ℝ) : ‖velocity γ t‖ = 1 := hu t
  obtain ⟨m, hm⟩ := A.exists_int_eq_add (fun t ht => by simpa [ht] using hunit t) B
  have h₀ := hm 0; have h₁ := hm 1; have h₂ := hm 2; norm_num at h₀ h₁ h₂; linarith
