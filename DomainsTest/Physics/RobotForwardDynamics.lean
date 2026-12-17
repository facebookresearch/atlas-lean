/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.RobotForwardDynamics
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Tests for robot forward dynamics -/

open Filter Matrix Set WantedExt.Physics
open scoped Matrix.Norms.Elementwise Topology

-- Unit mass and configuration-dependent gravity: holding q requires exactly torque q.
example (q u : Fin 1 → ℝ) :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (q, (0 : Fin 1 → ℝ))) (0, u - q) t) ↔ u = q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest⟩ := robot_forward_dynamics_control_affine
    (n := 1) (fun _ => 1) Prod.fst contDiff_const (fun _ => PosDef.one) contDiff_fst
  simpa [sub_eq_neg_add] using rest id (fun _ => rfl) q u

-- A torque step with an arbitrary value at the jump: the state passes continuously through the
-- initial condition, and the accelerations on the two open sides equal their respective torques.
example (l r v : Fin 1 → ℝ) :
    ∃ (I : Set ℝ) (x : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ)), IsOpen I ∧ 0 ∈ I ∧
      x 0 = 0 ∧ ContinuousAt x 0 ∧
      (∀ t ∈ I, x t = ∫ s in (0 : ℝ)..t,
        ((x s).2, if s < 0 then l else if s = 0 then v else r)) ∧
      (∀ t ∈ I, t < 0 → HasDerivAt x ((x t).2, l) t) ∧
      (∀ t ∈ I, 0 < t → HasDerivAt x ((x t).2, r) t) := by
  let τ (t : ℝ) := if t < 0 then l else if t = 0 then v else r
  have left {t : ℝ} (ht : t < 0) : τ =ᶠ[𝓝 t] fun _ => l := by
    filter_upwards [eventually_lt_nhds ht] with s hs using ite_eq_left hs
  have right {t : ℝ} (ht : 0 < t) : τ =ᶠ[𝓝 t] fun _ => r := by
    filter_upwards [eventually_gt_nhds ht] with s hs using by simp [τ, hs.not_gt, hs.ne']
  obtain ⟨_, _, _, _, _, existence, classicalODE, _⟩ := robot_forward_dynamics_control_affine
    (n := 1) (fun _ => 1) (fun _ => 0) contDiff_const (fun _ => PosDef.one) contDiff_const
  have pc : ∃ B : Set ℝ, (∀ a b : ℝ, (B ∩ Icc a b).Finite) ∧ ContinuousOn τ Bᶜ ∧
      ∀ t ∈ B, ∃ l r, Tendsto τ (𝓝[<] t) (𝓝 l) ∧ Tendsto τ (𝓝[>] t) (𝓝 r) := by
    refine ⟨{0}, fun _ _ => (finite_singleton _).inter_of_left _, ?_, ?_⟩
    · intro t ht
      rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h | h
      · exact (continuousAt_const.congr_of_eventuallyEq (left h)).continuousWithinAt
      · exact (continuousAt_const.congr_of_eventuallyEq (right h)).continuousWithinAt
    · rintro _ rfl
      refine ⟨l, r, (tendsto_congr' ?_).mpr tendsto_const_nhds,
        (tendsto_congr' ?_).mpr tendsto_const_nhds⟩
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0) using ite_eq_left hs
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        simp [τ, hs.not_gt, hs.ne']
  obtain ⟨I, x, hx, ht, hx₀, _⟩ := existence τ pc 0 0
  refine ⟨I, x, hx.1, ht, hx₀, hx.2.2.1.continuousAt (hx.1.mem_nhds ht), ?_, ?_, ?_⟩
  · intro t hI
    simpa [hx₀, τ] using (hx.2.2.2 0 ht t hI).2
  · intro t hI hlt
    simpa [τ, hlt] using classicalODE τ I x hx t hI
      (continuousAt_const.congr_of_eventuallyEq (left hlt))
  · intro t hI hgt
    simpa [τ, hgt.not_gt, hgt.ne'] using classicalODE τ I x hx t hI
      (continuousAt_const.congr_of_eventuallyEq (right hgt))

-- With no force or torque, comparison with the stationary solution on the whole line fixes
-- every solution starting at rest, but does not constrain its values outside its interval.
example (q : Fin 1 → ℝ) (J : Set ℝ) (y : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ))
    (hJ : IsOpen J) (hc : J.OrdConnected) (hy : ContinuousOn y J) (ht : 0 ∈ J) (hy₀ : y 0 = (q, 0))
    (hi : ∀ s ∈ J, ∀ t ∈ J,
      IntervalIntegrable (fun u => ((y u).2, (0 : Fin 1 → ℝ))) MeasureTheory.volume s t ∧
      y t = y s + ∫ u in s..t, ((y u).2, (0 : Fin 1 → ℝ))) :
    EqOn y (fun _ => (q, 0)) J := by
  obtain ⟨_, _, _, _, _, existence, _⟩ := robot_forward_dynamics_control_affine
    (n := 1) (fun _ => 1) (fun _ => 0) contDiff_const (fun _ => PosDef.one) contDiff_const
  obtain ⟨I, x, _, _, _, maxSol⟩ := existence (fun _ => 0)
    ⟨∅, by simp, continuousOn_const, by simp⟩ 0 (q, 0)
  obtain ⟨hmax, hrest⟩ := maxSol univ (fun _ => (q, 0))
    ⟨isOpen_univ, ordConnected_univ, continuousOn_const, by simp⟩ (mem_univ _) rfl
  have : I = univ := Set.eq_univ_of_univ_subset hmax
  subst I
  obtain ⟨hsub, heq⟩ := maxSol J y ⟨hJ, hc, hy, by simpa using hi⟩ ht hy₀
  exact heq.trans (hrest.symm.mono hsub)
