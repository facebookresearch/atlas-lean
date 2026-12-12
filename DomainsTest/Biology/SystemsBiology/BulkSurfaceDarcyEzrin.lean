/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.BulkSurfaceDarcyEzrin
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open EzrinPolarization

private def rates : Kinetics := ⟨1, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num,
  by norm_num, by norm_num⟩

-- Positive equilibrium below threshold, and its disappearance exactly at threshold.
example : rates.reaction 1 (1 / 2) = 0 := by
  rw [rates.reaction_eq_zero_iff_of_alpha_one rfl (by norm_num) (by norm_num)]
  norm_num [rates]

example {u : ℝ} (hu : 0 ≤ u) : rates.reaction 3 u = 0 ↔ u = 0 := by
  rw [rates.reaction_eq_zero_iff_of_alpha_one rfl (by norm_num) hu]
  norm_num [rates]

-- Saturation and the non-linear branch above saturation.
example : rates.reaction 1 1 = -2 ∧ rates.reaction 1 2 = -5 := by
  norm_num [rates, Kinetics.reaction, Kinetics.desorption, Kinetics.adsorption, Real.rpow_two]

-- At the saddle-node for α = 2 the double positive root must not be lost.
example : ({ rates with α := 2, coop_pos := by norm_num } : Kinetics).reaction 0 (1 / 2) = 0 := by
  norm_num [rates, Kinetics.reaction, Kinetics.desorption, Kinetics.adsorption, Real.rpow_two]

-- The reduced, frozen-reservoir model need not conserve membrane mass.
example : rates.reaction 0 (1 / 2) = 1 / 2 := by
  norm_num [rates, Kinetics.reaction, Kinetics.desorption, Kinetics.adsorption]

-- A positive uniform solution satisfies the complete unforced reduced system, not just the ODE.
example (C : Cell 2) : C.IsReducedSolution rates 1 1 (fun _ => 3 / 4) (fun _ => 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 3 / 4) := by
  refine ⟨zero_lt_one, zero_lt_one, fun _ _ => ⟨rfl, continuousOn_const⟩, ?_⟩
  intro t _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simp, ⟨∅, isCompact_empty, Set.empty_subset _, by simp⟩, by simp, by simp,
      fun _ _ => contDiffAt_const, ?_⟩
    intro ψ _
    simp [Cell.darcyPairing]
  · intro x _
    exact ⟨by simp [gradient_fun_const], differentiableAt_const _⟩
  · have hr : rates.reaction 0 (3 / 4) = 0 := by
      norm_num [rates, Kinetics.reaction, Kinetics.desorption, Kinetics.adsorption]
    refine ⟨fun _ _ => contDiffAt_const, ?_⟩
    intro φ _
    simp [Cell.membraneGrad, gradient_fun_const, hr]

open Set Metric MeasureTheory
open scoped RealInnerProductSpace

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem disk_sublevel : {x : Plane | ‖x‖ ^ 2 - 1 < 0} = ball 0 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_ball, dist_zero_right]
  constructor
  · intro h
    nlinarith [sq_nonneg (‖x‖ - 1)]
  · intro h
    nlinarith [mul_pos (sub_pos.mpr h) (by positivity : 0 < 1 + ‖x‖)]

private noncomputable def disk : Cell 1 where
  ρ x := ‖x‖ ^ 2 - 1
  smooth := (contDiff_norm_sq ℝ).sub contDiff_const
  regular x hx hg := by
    have hz : fderiv ℝ (fun z : Plane => ‖z‖ ^ 2 - 1) x x = 0 := by
      rw [← inner_gradient_left, hg]
      simp
    rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 : ℝ)).fderiv] at hz
    simp at hz
    norm_num [hz] at hx
  nonempty := ⟨0, by norm_num⟩
  bounded := disk_sublevel ▸ isBounded_ball
  convex := disk_sublevel ▸ convex_ball _ _

-- A unit point force at the disk center pairs positively with its own unit direction.
example : disk.darcyPairing (fun _ => 0) (Measure.dirac 0)
    (fun _ => EuclideanSpace.single 0 1) (fun _ => EuclideanSpace.single 0 1) = 1 := by
  simp [Cell.darcyPairing, EuclideanSpace.inner_single_left, EuclideanSpace.single]

-- No regular representative of the two-valued semicircle trace can be a stationary rate:
-- the connected circle would also have to attain the intermediate density 1/2.
example (u : Plane → ℝ) (hu : ∀ x ∈ sphere (0 : Plane) 1, u x = if 0 < x 0 then 3 / 4 else 0) :
    ¬ disk.IsMembraneRate rates 1 (fun _ => 0) (fun _ => 0) u (fun _ => 0) := by
  intro h
  have hboundary : frontier {x | disk.ρ x < 0} = sphere 0 1 := by
    change frontier {x : Plane | ‖x‖ ^ 2 - 1 < 0} = sphere 0 1
    rw [disk_sublevel, frontier_ball _ one_ne_zero]
  have hc : ContinuousOn u (sphere 0 1) := by
    intro x hx
    exact (h.1 x (hboundary.symm ▸ hx)).continuousAt.continuousWithinAt
  have hr : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let a : Plane := EuclideanSpace.single 0 (-1)
  let b : Plane := EuclideanSpace.single 0 1
  have ha : a ∈ sphere 0 1 := by simp [a, EuclideanSpace.single]
  have hb : b ∈ sphere 0 1 := by simp [b, EuclideanSpace.single]
  have hm : (1 / 2 : ℝ) ∈ Icc (u a) (u b) := by
    rw [hu a ha, hu b hb]
    norm_num [a, b, EuclideanSpace.single, mem_Icc]
  obtain ⟨x, hx, hmid⟩ := (isPreconnected_sphere hr 0 1).intermediate_value ha hb hc hm
  rw [hu x hx] at hmid
  split at hmid <;> norm_num at hmid
