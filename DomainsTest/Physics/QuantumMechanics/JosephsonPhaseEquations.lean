/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.QuantumMechanics.JosephsonPhaseEquations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum

open Complex Filter Set Topology
open Domains.Physics.QuantumMechanics.JosephsonPhaseEquations

-- The general form takes `ħ = -1`, which the realized wanted statement excludes. With `K = 1`,
-- `U₁ = U₂ = 0`, unit densities and the phases `θ₁ t = θ₂ t = t` on `ℝ`, the four phase equations
-- hold, so the amplitude `e^{i t}` solves the first amplitude equation.
example (t : ℝ) :
    Complex.I * ↑(-1 : ℝ) *
        derivWithin (fun x : ℝ => (↑(Real.sqrt 1) : ℂ) * exp (↑x * Complex.I)) univ t =
      ↑(0 : ℝ) * (↑(Real.sqrt 1) * exp (↑t * Complex.I)) +
        ↑(1 : ℝ) * (↑(Real.sqrt 1) * exp (↑t * Complex.I)) := by
  have h := (two_amplitude_phase_equations (ħ := -1) (K := 1) (by norm_num) univ
    ordConnected_univ (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun x => x)
    (fun x => x) (differentiableOn_const _) (differentiableOn_const _) differentiableOn_id
    differentiableOn_id (fun _ _ => one_pos) (fun _ _ => one_pos)).1
  refine ((h.2 fun x _ => ?_) t (mem_univ t)).1
  norm_num [derivWithin_univ]

-- On a one-point interval every derivative within it is `0`. With `K = 1`, `U₁ = U₂ = -1`, unit
-- densities and the phases `θ₁ t = θ₂ t = t`, the four phase equations hold at `0`, and the realized
-- statement gives `i ψ₁' = U₁ ψ₁ + K ψ₂` there with `ψ₁' = 0`, although `t ↦ e^{i t}` has
-- derivative `i` at `0` on `ℝ`.
example :
    Complex.I * ↑(1 : ℝ) *
        derivWithin (fun x : ℝ => (↑(Real.sqrt 1) : ℂ) * exp (↑x * Complex.I)) {0} 0 =
      ↑(-1 : ℝ) * (↑(Real.sqrt 1) * exp (↑(0 : ℝ) * Complex.I)) +
        ↑(1 : ℝ) * (↑(Real.sqrt 1) * exp (↑(0 : ℝ) * Complex.I)) := by
  have hnot : ¬AccPt (0 : ℝ) (𝓟 {0}) := fun h => by
    obtain ⟨y, ⟨-, hy⟩, hne⟩ := accPt_iff_nhds.1 h univ univ_mem
    exact hne hy
  have h := (WantedExt.Physics.josephson_phase_equations (ħ := 1) (K := 1) one_pos {0}
    ordConnected_singleton (fun _ => -1) (fun _ => -1) continuousOn_const continuousOn_const
    (fun _ => 1) (fun _ => 1) (fun x => x) (fun x => x) contDiffOn_const contDiffOn_const
    contDiffOn_id contDiffOn_id (fun _ _ => one_pos) (fun _ _ => one_pos)).1
  refine ((h.2 fun x hx => ?_) 0 (mem_singleton 0)).1
  rw [mem_singleton_iff] at hx
  subst hx
  simp only [derivWithin_zero_of_not_accPt hnot]
  norm_num
