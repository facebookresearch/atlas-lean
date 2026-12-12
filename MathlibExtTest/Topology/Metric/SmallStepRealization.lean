/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Metric.SmallStepRealization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.IntermediateValue

open Set Filter TopologicalSpace MathlibExt.SmallSteps
open scoped Topology

-- Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.7, p. 143: a bounded complex
-- sequence has a converging subsequence. The interpolant retains that same subsequence of values.
example {v : ℕ → ℂ} (hb : Bornology.IsBounded (range v)) : ∃ (u : ℕ → ℂ) (B φ : ℕ → ℕ) (z : ℂ),
    StrictMono B ∧ StrictMono φ ∧ (∀ n, u (B n) = v n) ∧
    Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) ∧
    Tendsto (v ∘ φ) atTop (𝓝 z) ∧ Tendsto (u ∘ (B ∘ φ)) atTop (𝓝 z) := by
  obtain ⟨u, B, hB, _, hit, hj⟩ := exists_small_step_interpolation v
  obtain ⟨z, _, φ, hφ, h⟩ := tendsto_subseq_of_bounded hb (fun n ↦ mem_range_self n)
  exact ⟨u, B, φ, z, hB, hφ, hit, hj, h, h.congr fun n ↦ (hit (φ n)).symm⟩

-- A nonclosed set: neither endpoint need be a term, yet both are subsequential limits.
example : ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo 0 1) ∧
    Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) ∧
    {x | MapClusterPt x atTop u} = Icc 0 1 := by
  obtain ⟨u, hu, hj, he⟩ := exists_small_step_clusterSet_eq_closure
    (isConnected_Ioo (zero_lt_one : (0 : ℝ) < 1)) (IsSeparable.of_separableSpace _)
  exact ⟨u, hu, hj, he.trans (closure_Ioo zero_ne_one)⟩

-- Compact planar continua require no separate separability hypothesis and no closure enlargement.
example {K : Set ℂ} (hk : IsCompact K) (hc : IsConnected K) :
    ∃ u : ℕ → ℂ, (∀ n, u n ∈ K) ∧ Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) ∧
      ∀ z, z ∈ K ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z) := by
  obtain ⟨u, hu, hj, he⟩ := exists_small_step_clusterSet_eq_closure hc hk.isSeparable
  rw [hk.isClosed.closure_eq] at he
  refine ⟨u, hu, hj, fun z ↦ ?_⟩
  rw [← he]; change MapClusterPt z atTop u ↔ _
  exact ⟨fun hz ↦ hz.tendsto_subseq, fun ⟨φ, hφ, h⟩ ↦ h.mapClusterPt.of_comp hφ.tendsto_atTop⟩

-- An unbounded example: a single sequence with vanishing jumps accumulates at every real number.
example : ∃ u : ℕ → ℝ, Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) ∧
    ∀ x : ℝ, MapClusterPt x atTop u := by
  obtain ⟨u, _, hj, he⟩ := exists_small_step_clusterSet_eq_closure
    (isConnected_univ (α := ℝ)) (IsSeparable.of_separableSpace _)
  rw [closure_univ] at he
  exact ⟨u, hj, fun x ↦ (Set.eq_univ_iff_forall.mp he) x⟩
