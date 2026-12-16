/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.IrrotationalWaterWaves
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

namespace FluidDynamics.IrrotationalWaterWaves

open Filter MetaMathlibExt Set
open scoped BigOperators Topology

private theorem gradient_constant {d : ℕ} (c : ℝ) (p : Point d) :
    gradient (fun _ => c) p = 0 := by
  apply Prod.ext
  · funext i
    simp [gradient, horizontalGradient, partialDeriv]
  · simp [gradient]

private theorem laplacian_constant {d : ℕ} (c : ℝ) (p : Point d) :
    laplacian (fun _ => c) p = 0 := by
  simp [laplacian, partialDeriv]

private theorem capillaryDivergence_constant {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    capillaryDivergence (fun _ => c) x = 0 := by
  simp [capillaryDivergence, horizontalGradient, partialDeriv]

-- The actual vertical derivative is one; there is no horizontal velocity.
example {d : ℕ} (p : Point d) : gradient (fun q => q.2) p = (0, 1) := by
  apply Prod.ext
  · funext i
    simp [gradient, horizontalGradient, partialDeriv]
  · exact deriv_id (x := p.2)

private def flatContainer : Set (Point 1) := {p | -1 < p.2}

-- Neither the flat surface itself nor points below the flat bed are in the fluid.
example (x : Fin 1 → ℝ) :
    (x, (-1 : ℝ) / 2) ∈ fluidDomain flatContainer (fun _ => 0) ∧
      (x, 0) ∉ fluidDomain flatContainer (fun _ => 0) ∧
      (x, -2) ∉ fluidDomain flatContainer (fun _ => 0) := by
  norm_num [fluidDomain, flatContainer]

private theorem deepRest (a σ : ℝ) (hσ : 0 ≤ σ) :
    IsSolution (d := 1) .infiniteDepth univ univ 1 σ (fun _ _ => a) (fun t _ => -a * t) := by
  refine {
    positive_dimension := Nat.zero_lt_one
    time_interval := ordConnected_univ
    gravity_pos := zero_lt_one
    surface_tension_nonneg := hσ
    container_open := isOpen_univ
    container_connected := isConnected_univ
    uniform_strip := ⟨1, zero_lt_one, fun _ _ _ _ _ _ => mem_univ _⟩
    elevation_differentiable := fun _ _ _ => ⟨differentiableAt_const _, differentiableAt_const _⟩
    capillary_regular := fun _ _ _ _ => contDiffAt_const
    harmonic := fun t _ p _ => ⟨contDiffAt_const, laplacian_constant (-a * t) p⟩
    bottom_condition := ?_
    surface_differentiable := ?_
    kinematic := ?_
    bernoulli := ?_ }
  · refine ⟨rfl, fun t _ x => ?_⟩
    have h : (fun y : ℝ => gradient (fun _ => -a * t) (x, y)) = fun _ => 0 :=
      funext fun y => gradient_constant (-a * t) (x, y)
    rw [h]
    exact tendsto_const_nhds
  · intro t ht x
    fun_prop
  · intro t ht x
    simp [gradient_constant]
  · intro t ht x
    dsimp only
    rw [deriv_const_mul_id]
    simp [gradient_constant, dot, capillaryDivergence_constant]

-- Flat water at rest satisfies the equations even with positive surface tension.
example : IsSolution (d := 1) .infiniteDepth univ univ 1 1 (fun _ _ => 0) (fun _ _ => 0) := by
  simpa using deepRest 0 1 zero_le_one

-- Raising the water to height one changes the Bernoulli gauge by −t, not by +t.
example : IsSolution (d := 1) .infiniteDepth univ univ 1 0 (fun _ _ => 1) (fun t _ => -t) := by
  simpa using deepRest 1 0 le_rfl

private theorem mem_flatBed (p : Point 1) :
    p ∈ wetBed flatContainer (fun _ => 0) ↔ p.2 = -1 := by
  have hf : frontier flatContainer = Prod.snd ⁻¹' {(-1 : ℝ)} := by
    change frontier (Prod.snd ⁻¹' Ioi (-1 : ℝ)) = Prod.snd ⁻¹' {(-1 : ℝ)}
    rw [← isOpenMap_snd.preimage_frontier_eq_frontier_preimage continuous_snd, frontier_Ioi]
  rw [wetBed, hf]
  change p.2 ∈ ({(-1 : ℝ)} : Set ℝ) ∧ p.2 < 0 ↔ p.2 = -1
  constructor
  · exact fun h => mem_singleton_iff.mp h.1
  · intro h
    exact ⟨mem_singleton_iff.mpr h, by rw [h]; norm_num⟩

private theorem partial_current (t : ℝ) (x : Fin 1 → ℝ) :
    partialDeriv (fun z : Fin 1 → ℝ => z 0 - t / 2) 0 x = 1 := by
  simp [partialDeriv, deriv_const_add_id]

private theorem gradient_current (t : ℝ) (p : Point 1) :
    gradient (fun q : Point 1 => q.1 0 - t / 2) p = (fun _ => 1, 0) := by
  apply Prod.ext
  · funext i
    rw [Fin.eq_zero i]
    exact partial_current t p.1
  · simp [gradient]

private theorem flatBed_noNormalFlow (t : ℝ) (p : Point 1) (hp : p.2 = -1) :
    NoNormalFlow flatContainer (fun q : Point 1 => q.1 0 - t / 2) p := by
  have hn : gradient (fun q : Point 1 => -1 - q.2) p = (0, -1) := by
    apply Prod.ext
    · funext i
      simp [gradient, horizontalGradient, partialDeriv]
    · exact deriv_const_sub_id (-1)
  refine ⟨univ, isOpen_univ, mem_univ _, fun q => -1 - q.2, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · change (-1 : ℝ) - p.2 = 0
    rw [hp, sub_self]
  · intro q hq
    exact sub_neg.symm
  · rw [hn]
    intro h
    have h' := congrArg Prod.snd h
    norm_num at h'
  · rw [gradient_current, hn]
    simp [dot]

-- Uniform horizontal current over a flat bed: the nonzero kinetic term fixes the gauge −t/2.
example : IsSolution (d := 1) .impermeable univ flatContainer 1 0
    (fun _ _ => 0) (fun t p => p.1 0 - t / 2) := by
  refine {
    positive_dimension := Nat.zero_lt_one
    time_interval := ordConnected_univ
    gravity_pos := zero_lt_one
    surface_tension_nonneg := le_rfl
    container_open := isOpen_lt continuous_const continuous_snd
    container_connected := ?_
    uniform_strip := ?_
    elevation_differentiable := fun _ _ _ => ⟨differentiableAt_const _, differentiableAt_const _⟩
    capillary_regular := fun h => (lt_irrefl 0 h).elim
    harmonic := ?_
    bottom_condition := ?_
    surface_differentiable := ?_
    kinematic := ?_
    bernoulli := ?_ }
  · have hc : Convex ℝ flatContainer :=
      (convex_Ioi (-1 : ℝ)).linear_preimage (LinearMap.snd ℝ (Fin 1 → ℝ) ℝ)
    exact hc.isConnected ⟨(0, 0), by norm_num [flatContainer]⟩
  · refine ⟨1 / 2, by norm_num, fun t ht x y hy _ => ?_⟩
    change (-1 : ℝ) < y
    exact (show (-1 : ℝ) < 0 - 1 / 2 by norm_num).trans_le hy
  · intro t ht p hp
    refine ⟨by fun_prop, ?_⟩
    have h : partialDeriv (fun z : Fin 1 → ℝ => z 0 - t / 2) 0 = fun _ => 1 :=
      funext (partial_current t)
    rw [laplacian, Fin.sum_univ_one, h]
    simp [partialDeriv]
  · intro t ht
    refine ⟨⟨(0, -1), (mem_flatBed _).2 rfl⟩, fun p hp => ⟨?_, ?_⟩⟩
    · fun_prop
    · exact flatBed_noNormalFlow t p ((mem_flatBed p).1 hp)
  · intro t ht x
    fun_prop
  · intro t ht x
    simp [gradient_current, horizontalGradient, partialDeriv, dotProduct]
  · intro t ht x
    dsimp only
    have h : deriv (fun τ : ℝ => x 0 - τ / 2) t = -(1 / 2) := by
      rw [deriv_const_sub, deriv_div_const, deriv_id'']
    norm_num [h, gradient_current, dot, dotProduct]

-- A spatially constant potential that drifts in time violates the fixed Bernoulli gauge.
example : ¬ IsSolution (d := 1) .infiniteDepth univ univ 1 0 (fun _ _ => 0) (fun t _ => t) := by
  intro h
  have hb := h.bernoulli 0 (mem_univ _) (0 : Fin 1 → ℝ)
  norm_num [gradient_constant, dot] at hb

end FluidDynamics.IrrotationalWaterWaves
