/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.KernelEnvelopeEquilibrium
import Mathlib.Tactic.NormNum

open Filter Topology Function

private def rows (i : Bool) : Finset Bool := {!i}
private noncomputable def weights (_ _ : Bool) : ℝ := 1

private noncomputable def ceiling : Bool → ℝ
  | false => 2
  | true => 1

private theorem ceiling_ge_one (i : Bool) : 1 ≤ ceiling i := by
  cases i <;> norm_num [ceiling]

private theorem swap_step (u : Bool → ℝ) (i : Bool) :
    kernelEnvelopeStep rows weights ceiling u i = min (ceiling i) (u (!i)) := by
  rw [kernelEnvelopeStep_apply]
  simp [rows, weights]

-- The lower cap in the swap bounds both equilibrium coordinates.
example : ∀ i : Bool,
    Tendsto (fun n ↦ ((kernelEnvelopeStep rows weights ceiling)^[n]) ceiling i) atTop (𝓝 1) := by
  obtain ⟨u, bounded, fixed, limit, greatest⟩ := exists_greatest_kernel_envelope_equilibrium
    rows weights ceiling (fun _ _ _ ↦ zero_le_one) (fun i ↦ zero_le_one.trans (ceiling_ge_one i))
  have lower (i : Bool) : 1 ≤ u i := by
    apply greatest (fun _ ↦ 1) ceiling_ge_one _ i
    intro j
    rw [swap_step]
    exact le_min (ceiling_ge_one j) le_rfl
  have true_bound : u true ≤ 1 := (bounded true).2
  have false_bound : u false ≤ 1 := calc
    u false = kernelEnvelopeStep rows weights ceiling u false := (congrFun fixed false).symm
    _ = min (ceiling false) (u true) := swap_step u false
    _ ≤ u true := min_le_right _ _
    _ ≤ 1 := true_bound
  intro i
  have exact_limit : u i = 1 := le_antisymm (by cases i; exacts [false_bound, true_bound]) (lower i)
  simpa only [exact_limit] using limit i

-- The constant-one fixed state obstructs decay despite the clipped iteration.
example : ¬ Tendsto (fun n ↦ ((kernelEnvelopeStep rows weights ceiling)^[n]) ceiling false)
    atTop (𝓝 0) := by
  intro decay
  have zero := (kernel_envelope_decay_iff_postfixed_zero rows weights ceiling
    (fun _ _ _ ↦ zero_le_one) (fun i ↦ zero_le_one.trans (ceiling_ge_one i)) false).mp decay
  have impossible := zero (fun _ ↦ 1) (fun j ↦ ⟨zero_le_one, ceiling_ge_one j⟩) (fun j ↦ by
    rw [swap_step]
    exact le_min (ceiling_ge_one j) le_rfl)
  norm_num at impossible
