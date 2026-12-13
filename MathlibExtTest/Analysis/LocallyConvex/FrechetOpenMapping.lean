/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LocallyConvex.FrechetOpenMapping
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Complex.Basic

/-! # Examples for the Fréchet open mapping theorem -/

open Filter Function Set FrechetOpenMapping
open scoped Topology BoundedContinuousFunction

namespace FrechetOpenMappingTest

-- The product carries its coordinatewise topology, not a supremum norm.
private noncomputable abbrev coord : (ℕ → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0

private theorem coord_onto : Surjective coord := fun z ↦ ⟨fun _ ↦ z, rfl⟩

example : IsOpenMap coord := isOpenMap_of_surjective coord coord_onto

example : IsClosed (coord.toLinearMap.graph : Set ((ℕ → ℂ) × ℂ)) :=
  (continuous_iff_isClosed_graph coord.toLinearMap).mp coord.continuous

example : Continuous (fun x : WeakSpace ℂ (ℕ → ℂ) ↦
    toWeakSpace ℂ ℂ (coord ((toWeakSpace ℂ (ℕ → ℂ)).symm x))) :=
  (continuous_iff_weak coord.toLinearMap).mp coord.continuous

example (x : ℕ → ℂ) : quotKerEquiv coord coord_onto (coord.ker.mkQ x) = x 0 :=
  quotKerEquiv_mk coord coord_onto x

example : IsClosed (coord.ker : Set (ℕ → ℂ)) ∧
    @CompleteSpace ((ℕ → ℂ) ⧸ coord.ker)
      (IsTopologicalAddGroup.rightUniformSpace ((ℕ → ℂ) ⧸ coord.ker)) :=
  ⟨coord.isClosed_ker, (quotient_frechet coord.ker coord.isClosed_ker).2.2.2.2⟩

example {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    Surjective (0 : E →L[𝕜] F) ↔ Subsingleton F := by
  constructor
  · intro ho
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, hx⟩ := ho a
    obtain ⟨y, hy⟩ := ho b
    exact hx.symm.trans hy
  · exact fun _ y ↦ ⟨0, Subsingleton.elim _ _⟩

private noncomputable def inclusion : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ → ℝ) :=
  ContinuousLinearMap.pi fun n ↦ BoundedContinuousFunction.evalCLM ℝ n

private theorem not_surjective_inclusion : ¬Surjective inclusion := by
  intro h
  obtain ⟨f, hf⟩ := h (fun n ↦ (n : ℝ))
  obtain ⟨n, hn⟩ := exists_nat_gt ‖f‖
  have he : f n = (n : ℝ) := congrFun hf n
  have bound := f.norm_coe_le_norm n
  rw [he, Real.norm_natCast] at bound
  exact (not_lt_of_ge bound) hn

example : IsMeagre (range inclusion) := isMeagre_range_of_not_surjective inclusion
  not_surjective_inclusion

private theorem dense_inclusion : DenseRange inclusion := by
  intro y
  let clip (n : ℕ) (t : ℝ) := max (-(n : ℝ)) (min n t)
  have bounded (n : ℕ) (i : ℕ) : ‖clip n (y i)‖ ≤ n := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_left _ _)⟩
  let f (n : ℕ) := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i ↦ clip n (y i)) n (bounded n)
  apply mem_closure_of_tendsto (b := atTop) (f := fun n ↦ inclusion (f n))
  · refine tendsto_pi_nhds.2 fun i ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |y i|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb : |y i| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
    change y i = max (-(n : ℝ)) (min n (y i))
    rw [min_eq_right (abs_le.mp hb).2, max_eq_right (abs_le.mp hb).1]
  · exact Eventually.of_forall fun n ↦ mem_range_self (f n)

-- Here the proper meagre image is dense: replacing “meagre in the target” by “closed” fails.
example : ¬ IsClosed (range inclusion) := by
  intro hc
  apply not_surjective_inclusion
  apply range_eq_univ.mp
  rw [← hc.closure_eq, dense_inclusion.closure_eq]

end FrechetOpenMappingTest
