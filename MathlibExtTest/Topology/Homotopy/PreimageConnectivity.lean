/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.PreimageConnectivity
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Analysis.Normed.Module.Connected

/-! # Inverse images of pairs for the real circle covering and a missing component -/

open Topology ContinuousMap Set Metric Function
open scoped unitInterval
noncomputable section
namespace PreimageConnectivityTest

private abbrev circle := AddCircle (1 : ℝ)
private abbrev wrap : C(ℝ, circle) := ⟨(↑), (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩
private theorem serre : wrap.IsSerreFibration :=
  isSerreFibration_of_isCoveringMap (AddCircle.isCoveringMap_coe 1)
private abbrev disk := ↥(closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
private def origin : disk := ⟨0, mem_closedBall_self zero_le_one⟩
private def height : C(disk, ℝ) := ⟨fun z ↦ 5 * z.val 0,
  continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)⟩

-- Prescribing the real starting sheet matters: the entire lift is forced, not just its
-- value at the center, even though all integer translates project to the same map.
example : ∃ g : C(disk, ℝ), (∀ z, wrap (g z) = wrap (height z)) ∧ ∀ z, g z = 3 + height z := by
  have hh : wrap (3 : ℝ) = wrap (height origin) := by
    have e : wrap 3 = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨3, by norm_num⟩
    rw [e]; simp [height, origin, wrap]
  obtain ⟨g, hi, hl⟩ := serre.exists_diskLift (wrap.comp height) origin 3 hh
  let h : C(disk, ℝ) := ⟨fun z ↦ 3 + height z, continuous_const.add height.continuous⟩
  have eq (z : disk) : wrap (h z) = wrap (height z) := by
    change (((3 : ℝ) + height z : ℝ) : circle) = _; rw [AddCircle.coe_add]
    have e : wrap 3 = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨3, by norm_num⟩
    change wrap 3 + wrap (height z) = _; rw [e, zero_add]
  have : PathConnectedSpace disk := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) zero_le_one)
  have same := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq g.continuous h.continuous
    (funext (fun z ↦ (hl z).trans (eq z).symm)) origin (by rw [hi]; simp [h, height, origin])
  exact ⟨g, hl, congr_fun same⟩

-- The two integers zero and one cannot be joined inside the fiber, although they can in ℝ.
-- This obstructs degree-one connectivity below, whereas the degree-zero assertion holds.
example : IsNConnectedPair 0 ({0} : Set circle) ∧ ¬ IsNConnectedPair 1 ({0} : Set circle) := by
  constructor
  · refine ⟨fun b ↦ ⟨⟨0, rfl⟩, PathConnectedSpace.joined _ _⟩, ?_⟩; intro k hk; omega
  · intro hb; have h := serre.isNConnectedPair_preimage hb
    let F := wrap ⁻¹' ({0} : Set circle)
    let a : F := ⟨0, rfl⟩
    let b : F := ⟨1, AddCircle.coe_period 1⟩
    obtain ⟨γ⟩ := h.joined_of_joined_val (a := a) (b := b) (PathConnectedSpace.joined _ _)
    have : DiscreteTopology F := ((AddCircle.isCoveringMap_coe (1 : ℝ)) 0).discreteTopology_fiber
    have eq := γ.continuous.isConst_of_preconnectedSpace (0 : I) 1
    rw [γ.source, γ.target] at eq
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val eq)

-- A lift of this same base homotopy from this same initial map can move even at
-- stationary parameters: the second coordinate is free. Demand a lift which fixes
-- the whole closed rim, not merely one endpoint.
private abbrev proj : C(ℝ × ℝ, ℝ) := .fst
private theorem proj_serre : proj.IsSerreFibration := by
  intro n g H hg
  exact ⟨H.prodMk ((ContinuousMap.snd.comp g).comp .snd), fun x ↦ Prod.ext (hg x) rfl,
    fun _ ↦ rfl⟩
private def movie : C(I × disk, ℝ) := ⟨fun z ↦ z.1.val * (1 - ‖z.2.val‖), by fun_prop⟩
private def rim : Set disk := {z | ‖z.val‖ = 1}
private def start : C(disk, ℝ × ℝ) := (ContinuousMap.const _ 0).prodMk height

example : (∃ L : C(I × disk, ℝ × ℝ), (∀ x, L (0, x) = start x) ∧ (∀ z, proj (L z) = movie z) ∧
    ∀ x ∈ rim, ∀ t, L (t, x) = start x) ∧
    ∃ M : C(I × disk, ℝ × ℝ), (∀ x, M (0, x) = start x) ∧ (∀ z, proj (M z) = movie z) ∧
      ∀ x, M (1, x) ≠ start x := by
  constructor
  · apply proj_serre.exists_lift_fixed_closed
      (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const)
    · intro x; simp [movie, start]
    · intro x hx t; change ‖x.val‖ = 1 at hx; simp [movie, hx]
  · let drift : C(I × disk, ℝ) := ⟨fun z ↦ height z.2 + z.1.val, by fun_prop⟩
    refine ⟨movie.prodMk drift, fun x ↦ ?_, fun _ ↦ rfl, fun x e ↦ ?_⟩
    · apply Prod.ext <;> simp [movie, drift, start]
    · have h := congrArg Prod.snd e; change height x + 1 = height x at h; linarith

-- Non-surjective Serre fibrations need not reflect connectivity, already on components.
example : ∃ p : C(Unit, Bool), p.IsSerreFibration ∧ IsNConnectedPair 0 (p ⁻¹' {false}) ∧
    ¬ IsNConnectedPair 0 ({false} : Set Bool) := by
  let p : C(Unit, Bool) := .const _ false
  refine ⟨p, ?_, ?_, ?_⟩
  · intro n g H hg; refine ⟨g.comp .snd, fun _ ↦ rfl, fun z ↦ ?_⟩
    let q := H.comp ((ContinuousMap.id I).prodMk (.const _ z.2))
    exact (hg z.2).symm.trans (q.continuous.isConst_of_preconnectedSpace 0 z.1)
  · have eq : p ⁻¹' {false} = univ := eq_univ_of_forall fun _ ↦ rfl
    rw [eq]; exact IsNConnectedPair.univ ..
  · intro h; obtain ⟨b, ⟨γ⟩⟩ := h.1 true
    have eq := γ.continuous.isConst_of_preconnectedSpace (0 : I) 1
    rw [γ.source, γ.target, show b.val = false from b.2] at eq; cases eq

end PreimageConnectivityTest
