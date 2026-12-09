/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.StokesFlowSphere
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Stokes flow past a sphere

For radius `2`, viscosity `3`, ambient pressure `5`, and unit stream velocity along the first
coordinate, the tests check smoothness away from the origin, the exterior equations, no slip,
far-field limits, axial and transverse traction, integrability, and nonzero total drag.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Sections 3.4–3.4.1,
Eqs. (3.26)–(3.27), stress tensor (3.5), pp. 77–83,
https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf.
-/

open Filter MeasureTheory
open scoped ContDiff Topology

namespace MathlibExtTest.Physics.StokesFlowSphere

private noncomputable def stream : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

private lemma stream_norm : ‖stream‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [stream, Fin.sum_univ_succ]

private noncomputable def u (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  stream - (3 * 2 / (4 * ‖x‖)) • (stream + (inner ℝ stream x / ‖x‖ ^ 2) • x) -
    ((2 : ℝ) ^ 3 / (4 * ‖x‖ ^ 3)) • (stream - (3 * inner ℝ stream x / ‖x‖ ^ 2) • x)

private noncomputable def p (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  5 - (3 * 3 * 2 / 2) * (inner ℝ stream x / ‖x‖ ^ 3)

private noncomputable def σ (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -(p x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
    (3 : ℝ) • (fderiv ℝ u x + ContinuousLinearMap.adjoint (fderiv ℝ u x))

private noncomputable def dA : Measure (EuclideanSpace ℝ (Fin 3)) :=
  ENNReal.ofReal ((2 : ℝ) ^ 2) • Measure.map
    (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (2 : ℝ) • (y : EuclideanSpace ℝ (Fin 3)))
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

example : ContDiffAt ℝ ∞ u stream := by
  have h := (MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).1
  apply h.contDiffAt
  apply isOpen_compl_singleton.mem_nhds
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro he
  have hn := stream_norm
  simp [he] at hn

example : ContDiffAt ℝ ∞ p stream := by
  have h := (MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.1
  apply h.contDiffAt
  apply isOpen_compl_singleton.mem_nhds
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro he
  have hn := stream_norm
  simp [he] at hn

example : (3 : ℝ) • Laplacian.laplacian u ((3 : ℝ) • stream) =
    gradient p ((3 : ℝ) • stream) := by
  exact ((MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.2.1
    ((3 : ℝ) • stream) (by norm_num [norm_smul, stream_norm])).1

example : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
    (fderiv ℝ u ((3 : ℝ) • stream)).toLinearMap = 0 := by
  exact ((MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.2.1
    ((3 : ℝ) • stream) (by norm_num [norm_smul, stream_norm])).2

example : u ((2 : ℝ) • stream) = 0 := by
  exact (MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.2.2.1
    ((2 : ℝ) • stream) (by norm_num [norm_smul, stream_norm])

example : Tendsto (fun x => ‖u x‖)
    (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 (1 : ℝ)) := by
  have h := (MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.2.2.2.1
  simpa only [u, stream_norm] using h.norm

example : Tendsto (fun x => p x - 5)
    (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 (0 : ℝ)) := by
  have h := (MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.2.2.2.2.1
  simpa [p] using h.sub_const 5

example : σ ((2 : ℝ) • stream) stream = (-11 / 4 : ℝ) • stream := by
  have h := (MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.2.2.2.2.2.1
    ((2 : ℝ) • stream) (by norm_num [norm_smul, stream_norm])
  change σ ((2 : ℝ) • stream) ((2 : ℝ)⁻¹ • ((2 : ℝ) • stream)) = _ at h
  norm_num [smul_smul] at h
  rw [h]
  rw [← neg_smul, ← add_smul]
  norm_num

private noncomputable def transverse : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 0]

private lemma transverse_norm : ‖transverse‖ = 2 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [transverse, Fin.sum_univ_succ]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

example : u transverse = 0 := by
  exact (MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.2.2.1
    transverse transverse_norm

example : σ transverse ((1 / 2 : ℝ) • transverse) =
    (-5 / 2 : ℝ) • transverse + (9 / 4 : ℝ) • stream := by
  have h := (MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.2.2.2.2.2.1
    transverse transverse_norm
  change σ transverse ((2 : ℝ)⁻¹ • transverse) = _ at h
  convert! h using 1 <;> ext i <;> simp [smul_eq_mul]; ring

example : Integrable (fun x => σ x ((1 / 2 : ℝ) • x)) dA := by
  have h := (MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.2.2.2.2.2.2.1
  unfold σ u p dA
  simpa only [one_div] using h

example : inner ℝ stream (∫ x, σ x ((1 / 2 : ℝ) • x) ∂dA) = 36 * Real.pi := by
  have h := (MathlibExt.Physics.stokes_flow_past_sphere
    (R := 2) (μ := 3) (P_infty := 5) (by norm_num) (by norm_num) stream).2.2.2.2.2.2.2.2
  have he : (∫ x, σ x ((1 / 2 : ℝ) • x) ∂dA) = (6 * Real.pi * 3 * 2) • stream := by
    unfold σ u p dA
    simpa only [one_div] using h
  rw [he]
  simp [inner_smul_right, stream_norm]
  ring

end MathlibExtTest.Physics.StokesFlowSphere
