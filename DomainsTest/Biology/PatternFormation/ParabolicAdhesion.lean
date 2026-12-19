/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.ParabolicAdhesion
import Domains.Biology.PatternFormation.AdhesionPotential
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum

/-! # Admissibility and sensing-radius checks for the cell-adhesion equation -/

open KineticAdhesion MeasureTheory Metric
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

-- The operator as defined at zero is not the small-positive-radius gradient limit.
example {d : ℕ} (F : ℝ → ℝ) (u : E d → ℝ) (x : E d) : adhesionVelocity 0 F u x = 0 := by
  simp [adhesionVelocity]

-- At distance one inside a sensing ball of radius two, unit force integrates over [1,2].
example {d : ℕ} {z : E d} (hz : ‖z‖ = 1) :
    adhesionPotential 2 (fun _ => 1) z = (2 * volume.real (ball (0 : E d) 2))⁻¹ := by
  norm_num [adhesionPotential, hz]

-- A divergent velocity integral is not a zero-mass solution of the scaled equation.
example {d : ℕ} {c : ℝ → E d → E d → ℝ} {ε a r t : ℝ} {F : ℝ → ℝ} {χ : E d → ℝ}
    {q : E d → sphere (0 : E d) 1 → ℝ} {x : E d} (hc : ¬ IntegrableOn (c t x) (closedBall 0 1)) :
    ¬ IsScaledKineticBalanceAt ε a r t F χ q c := by
  intro h
  exact hc (by simpa using h.1.1 t x (fun _ => 1) continuous_const)

-- Zero positive-scale densities cannot select a different, nonzero tested mass at scale zero.
open Filter Topology in
open scoped ContDiff in
example {d : ℕ} {c : ℝ → ℝ → E d → E d → ℝ} {a r t : ℝ} {F : ℝ → ℝ} {χ : E d → ℝ}
    {q : E d → sphere (0 : E d) 1 → ℝ} (g : E d → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hz : ∀ e > 0, ∀ x v, c e t x v = 0)
    (h₀ : testedMoment (c 0 t) g 1 ≠ 0) : ¬ HasRegularMomentLimit a r t F χ q c := by
  intro h
  have hweak := (h.2 g hg hgc 1 contDiff_const).1
  apply h₀
  apply tendsto_nhds_unique hweak
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  simp [testedMoment, KineticRelaxation.velocityMoment, hz e he]
