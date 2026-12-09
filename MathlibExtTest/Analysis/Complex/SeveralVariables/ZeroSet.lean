/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.ZeroSet
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

open Set Metric Filter Topology

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables

/-! The complement of the zero set of `z₀ z₁` in `ℂ²` is path-connected and dense. -/

example : IsPathConnected {z : Fin 2 → ℂ | z ∈ univ ∧ z 0 * z 1 ≠ 0} :=
  isPathConnected_setOf_ne_zero isOpen_univ isPreconnected_univ (by fun_prop)
    ⟨1, mem_univ _, by simp⟩

example : univ ⊆ closure {z : Fin 2 → ℂ | z ∈ univ ∧ z 0 * z 1 ≠ 0} :=
  subset_closure_setOf_ne_zero isOpen_univ isPreconnected_univ (by fun_prop)
    ⟨1, mem_univ _, by simp⟩

/-! On a ball in `ℂ³`, the zero set of a holomorphic function is never a single point. -/

example {f : (Fin 3 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (z₀ : Fin 3 → ℂ) :
    {z | z ∈ ball (0 : Fin 3 → ℂ) 1 ∧ f z = 0} ≠ {z₀} :=
  setOf_eq_zero_ne_singleton (by simp) isOpen_ball hf z₀

/-! The fibre of `z₀ z₁` over `1` in `ℂ²` contains points of arbitrarily large norm. -/

example (R : ℝ) : ∃ z : Fin 2 → ℂ, z 0 * z 1 = 1 ∧ R < ‖z‖ :=
  exists_eq_and_lt_norm (f := fun z : Fin 2 → ℂ => z 0 * z 1) (by simp) (by fun_prop)
    ⟨1, by simp⟩ R

/-! The fibre of `z₀ z₁` over `1` in `ℂ²` is unbounded. -/

example : ¬Bornology.IsBounded ((fun z : Fin 2 → ℂ => z 0 * z 1) ⁻¹' {1}) :=
  not_isBounded_preimage_singleton (by simp) (by fun_prop) ⟨1, by simp⟩

/-! On the punctured ball of `ℂ²`, the complement of the zero set of `z₀` is connected. -/

example : IsConnected {z : Fin 2 → ℂ | z ∈ ball 0 1 \ {0} ∧ z 0 ≠ 0} := by
  refine isConnected_setOf_ne_zero (isOpen_ball.sdiff isClosed_singleton)
    (isConnected_ball_diff_singleton ?_ 0 one_pos).isPreconnected (by fun_prop)
    ⟨fun _ => 1 / 2, ⟨?_, ?_⟩, by norm_num⟩
  · rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  · rw [mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    intro i
    norm_num
  · intro h
    have := congrFun (mem_singleton_iff.1 h) 0
    norm_num at this

/-! The zero `0` of `z₀ z₁` in `ℂ²` is not isolated. -/

example : ∃ᶠ z in 𝓝[≠] (0 : Fin 2 → ℂ), z 0 * z 1 = 0 :=
  frequently_eq_zero_nhdsNE (f := fun z : Fin 2 → ℂ => z 0 * z 1) (by simp) isOpen_univ
    (by fun_prop) (Set.mem_univ 0) (by simp)

end MathlibExtTest.SeveralComplexVariables
