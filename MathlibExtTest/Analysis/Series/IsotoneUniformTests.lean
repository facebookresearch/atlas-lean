/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.IsotoneUniformTests
import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter Finset MathlibExt.IsotoneConvergence
open scoped Topology

-- ℕ has no upper bound for infinitely many terms of its identity sequence.
example : ∃ g : ℕ → ℕ → ℝ, (∀ n, Monotone (g n)) ∧
    (∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 0)) ∧ ¬TendstoUniformly g (fun _ ↦ 0) atTop := by
  by_contra! miss
  obtain ⟨a, ha⟩ := ((uniformly_null_monotone_iff_visits (X := ℕ)).mp miss).1 id
  obtain ⟨n, h₁, h₂⟩ := frequently_atTop.mp ha (a + 1)
  change n ≤ a at h₂; omega

-- On a domain with both endpoints, all values are small simultaneously.
example {X : Type*} [Preorder X] [OrderTop X] [OrderBot X] {g : ℕ → X → ℝ}
    (hm : ∀ n, Monotone (g n)) (hl : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x, |g n x| < 1 := by
  have hu := (uniformly_null_monotone_iff_visits (X := X)).mpr
    ⟨fun _ ↦ ⟨⊤, (Eventually.of_forall fun _ ↦ le_top).frequently⟩,
      fun _ ↦ ⟨⊥, (Eventually.of_forall fun _ ↦ bot_le).frequently⟩⟩ g hm hl
  simpa only [Real.dist_eq, zero_sub, abs_neg] using Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one

-- Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.9, p. 152. The terms need not
-- be positive, and the partial sums converge in their given order on the entire unit interval.
example (f : ℕ → Icc (0 : ℝ) 1 → ℝ) (F : Icc (0 : ℝ) 1 → ℝ) (hm : ∀ n, Monotone (f n))
    (h : ∀ x, Tendsto (fun N ↦ ∑ n ∈ range N, f n x) atTop (𝓝 (F x))) :
    TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) F atTop := by
  apply uniformly_convergent_monotone_series_iff_visits.mpr _ f F hm h
  exact ⟨fun z ↦ ⟨⟨1, by simp⟩, (Eventually.of_forall fun n ↦ (z n).property.2).frequently⟩,
    fun z ↦ ⟨⟨0, by simp⟩, (Eventually.of_forall fun n ↦ (z n).property.1).frequently⟩⟩

-- The reversed order on ℕ has a top but the missing lower bound obstructs the series criterion.
example : ∃ (f : ℕ → ℕᵒᵈ → ℝ) (F : ℕᵒᵈ → ℝ), (∀ n, Monotone (f n)) ∧
    (∀ x, Tendsto (fun N ↦ ∑ n ∈ range N, f n x) atTop (𝓝 (F x))) ∧
    ¬TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) F atTop := by
  by_contra! h
  obtain ⟨a, ha⟩ := ((uniformly_convergent_monotone_series_iff_visits (X := ℕᵒᵈ)).mp h).2
    (fun n ↦ OrderDual.toDual n)
  obtain ⟨n, h₁, h₂⟩ := frequently_atTop.mp ha (OrderDual.ofDual a + 1)
  change n ≤ OrderDual.ofDual a at h₂; omega

-- A single finite set suffices to bracket each point of a countable domain satisfying the test.
example {X : Type*} [Preorder X] [Countable X]
    (H : ∀ (f : ℕ → X → ℝ) (F : X → ℝ), (∀ n, Monotone (f n)) →
      (∀ x, Tendsto (fun N ↦ ∑ n ∈ range N, f n x) atTop (𝓝 (F x))) →
      TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) F atTop) :
    ∃ A : Finset X, ∀ x, ∃ a ∈ A, ∃ b ∈ A, a ≤ x ∧ x ≤ b := by
  classical
  obtain ⟨⟨T, hT⟩, B, hB⟩ := countable_uniform_series_iff_finite_bounds.mp H
  refine ⟨T ∪ B, fun x ↦ ?_⟩
  obtain ⟨a, ha, hax⟩ := hB x
  obtain ⟨b, hb, hxb⟩ := hT x
  exact ⟨a, mem_union_right _ ha, b, mem_union_left _ hb, hax, hxb⟩

-- Finite preorders need no least or greatest element for the positive conclusion.
example {X : Type*} [Preorder X] [Fintype X] (f : ℕ → X → ℝ) (F : X → ℝ)
    (hm : ∀ n, Monotone (f n)) (h : ∀ x, Tendsto (fun N ↦ ∑ n ∈ range N, f n x) atTop (𝓝 (F x))) :
    TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) F atTop := by
  apply countable_uniform_series_iff_finite_bounds.mpr _ f F hm h
  exact ⟨⟨Finset.univ, fun x ↦ ⟨x, mem_univ _, le_rfl⟩⟩,
    ⟨Finset.univ, fun x ↦ ⟨x, mem_univ _, le_rfl⟩⟩⟩
