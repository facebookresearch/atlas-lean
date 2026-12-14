/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Dual.NullSpaceOfDualMap

open LinearMap Module

-- Distinct source and target dimensions: the zero map from a line to a plane has dual nullity two.
example : finrank ℚ (ker (0 : ℚ →ₗ[ℚ] ℚ × ℚ).dualMap) = 2 := by
  rw [finrank_ker_dualMap, LinearMap.ker_zero]
  simp [Module.finrank_prod]

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

-- The generator of the dual kernel may be zero, even without finite-dimensionality.
example (T : V →ₗ[K] W) (h : ker T.dualMap = ⊥) : Function.Surjective T := by
  apply range_eq_top.mp
  simpa using T.range_eq_ker_of_ker_dualMap_eq_span (φ := 0) (by simpa using h)

-- A single generator of the dual image tests whether a vector vanishes under the original map.
example (T : V →ₗ[K] W) (ψ : Dual K V) (h : range T.dualMap = K ∙ ψ) (v : V) :
    T v = 0 ↔ ψ v = 0 := by
  change v ∈ ker T ↔ v ∈ ker ψ
  rw [T.ker_eq_ker_of_range_dualMap_eq_span h]
