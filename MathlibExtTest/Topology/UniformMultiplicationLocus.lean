/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.UniformMultiplicationLocus
import Mathlib.Tactic.Linarith

open Filter Set Bornology MathlibExt.UniformOperations
open scoped Topology UniformConvergence

-- Coordinatewise translations have one radius even when the translation amounts are unbounded.
example {X : Type*} (c : X → ℝ) (f : X →ᵤ ℝ) :
    ContinuousAt (fun h : X →ᵤ ℝ ↦ UniformFun.ofFun (fun x ↦ h x + c x)) f := by
  apply (continuousAt_coordinatewise_iff (fun x y ↦ y + c x) f).mpr
  intro ε hε
  exact ⟨ε, hε, fun x y hy ↦ by simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hy⟩

-- Every map y ↦ x * y is continuous at zero, but no positive radius works for all x.
example : ¬ContinuousAt (fun h : ℝ →ᵤ ℝ ↦ UniformFun.ofFun (fun x ↦ x * h x))
    (UniformFun.ofFun (fun _ : ℝ ↦ (0 : ℝ))) := by
  intro hc
  obtain ⟨δ, hδ, h⟩ := (continuousAt_coordinatewise_iff (fun x y : ℝ ↦ x * y) _).mp hc 1 zero_lt_one
  have near : dist (0 : ℝ) (δ / 2) < δ := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have far := h (δ / 2)⁻¹ (δ / 2) near
  change dist ((δ / 2)⁻¹ * 0) ((δ / 2)⁻¹ * (δ / 2)) < 1 at far
  rw [mul_zero, inv_mul_cancel₀ (half_pos hδ).ne'] at far
  norm_num [Real.dist_eq] at far

-- Any two constant factors give a continuity point, on an arbitrary set including the empty set.
example {X : Type*} (a b : ℝ) :
    ContinuousAt (fun p : (X →ᵤ ℝ) × (X →ᵤ ℝ) ↦ UniformFun.ofFun (fun x ↦ p.1 x * p.2 x))
      (UniformFun.ofFun (fun _ ↦ a), UniformFun.ofFun (fun _ ↦ b)) := by
  apply (continuousAt_pointwise_mul_iff _ _).mpr
  exact ⟨isBounded_singleton.subset range_const_subset,
    isBounded_singleton.subset range_const_subset⟩

private lemma unbounded_identity : ¬IsBounded (range (id : ℝ → ℝ)) := by
  intro h
  obtain ⟨C, hc⟩ := Metric.isBounded_range_iff.mp h
  have H := hc (|C| + 1) 0
  simp only [id_eq, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < |C| + 1)] at H
  linarith [le_abs_self C]

-- The pair of identity limits from the hint to Jiří Lebl, *Basic Analysis I*, v6.3, §6.1,
-- Exercise 6.1.6, p. 232, is a discontinuity point of multiplication.
example : ¬ContinuousAt (fun p : (ℝ →ᵤ ℝ) × (ℝ →ᵤ ℝ) ↦ UniformFun.ofFun (fun x ↦ p.1 x * p.2 x))
    (UniformFun.ofFun id, UniformFun.ofFun id) := by
  intro hc; exact unbounded_identity ((continuousAt_pointwise_mul_iff _ _).mp hc).1

-- Boundedness of the product is not enough: here the product is identically zero.
example : ¬ContinuousAt (fun p : (ℝ →ᵤ ℝ) × (ℝ →ᵤ ℝ) ↦ UniformFun.ofFun (fun x ↦ p.1 x * p.2 x))
    (UniformFun.ofFun (fun _ ↦ 0), UniformFun.ofFun id) := by
  intro hc; exact unbounded_identity ((continuousAt_pointwise_mul_iff _ _).mp hc).2
