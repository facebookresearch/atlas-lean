/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.BallCardinalities
import Mathlib.Topology.Instances.Nat
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Rat
import Mathlib.SetTheory.Cardinal.Regular

/-! # Isolated centers, concrete ball sizes, and cardinal attainment -/

open Metric Set Filter Topology Cardinal
open scoped Cardinal

namespace BallCardinalitiesTest

-- Lebl I 7.2.17(a): one finite positive ball gives an open singleton, hence a singleton ball.
example {X : Type*} [MetricSpace X] (x : X) :
    (∃ r > 0, ball x r = {x}) ∨ ∀ r > 0, (ball x r).Infinite := by
  by_cases h : ∃ r > 0, (ball x r).Finite
  · obtain ⟨r, hr, hf⟩ := h
    have ho := isOpen_singleton_of_finite_mem_nhds x (ball_mem_nhds x hr) hf
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (mem_singleton x))
    exact Or.inl ⟨δ, hδ, Subset.antisymm hsub (singleton_subset_iff.mpr (mem_ball_self hδ))⟩
  · exact Or.inr fun r hr ↦ Set.not_finite.mp (fun hf ↦ h ⟨r, hr, hf⟩)

-- Lebl I 7.2.17(b): every ball of the usual infinite space of natural numbers is finite.
example : Infinite ℕ ∧ ∀ (x : ℕ) (r : ℝ), 0 < r → (ball x r).Finite := by
  refine ⟨inferInstance, fun x r _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hf := (finite_ball_nat_succ_iff_proper_discrete x).2 ⟨inferInstance, inferInstance⟩ n
  exact hf.subset (ball_subset_ball (by linarith))

-- The converse implication requires only one fixed center.
example {X : Type*} [MetricSpace X] (x : X) (h : ∀ n : ℕ, (ball x (n + 1 : ℝ)).Finite) :
    DiscreteTopology X := ((finite_ball_nat_succ_iff_proper_discrete x).1 h).2

-- Lebl I 7.2.17(c): every positive-radius rational ball is countably infinite.
example (q : ℚ) {r : ℝ} (hr : 0 < r) : (ball q r).Countable ∧ (ball q r).Infinite :=
  ⟨Set.to_countable _, infinite_of_mem_nhds q (ball_mem_nhds q hr)⟩

-- Lebl I 7.2.17(d): in fact each prescribed center has an uncountable positive-radius ball.
example {X : Type*} [MetricSpace X] [Uncountable X] (x : X) :
    ∃ r > 0, ¬ (ball x r).Countable := by
  by_contra! h
  have hle (n : ℕ) : #(univ ∩ ball x (n + 1 : ℝ) : Set X) ≤ ℵ₀ := by
    simpa only [univ_inter, mk_le_aleph0_iff, Set.countable_coe_iff] using h (n + 1) (by positivity)
  have hsup := ciSup_le' hle
  rw [iSup_mk_inter_ball_nat_succ, mk_univ] at hsup
  exact (aleph0_lt_mk (α := X)).not_ge hsup

-- The first uncountable cardinal has uncountable cofinality, so this case attains the supremum.
example {X : Type*} [MetricSpace X] (s : Set X) (hs : #s = ℵ₁) (x : X) :
    ∃ n : ℕ, #(s ∩ ball x (n + 1 : ℝ) : Set X) = ℵ₁ := by
  rw [← hs]
  apply exists_mk_inter_ball_eq_of_uncountable_cof
  rw [hs, isRegular_aleph_one.cof_ord]
  exact aleph0_lt_aleph_one

-- Countable cofinality need not suffice: no finite-radius ball of naturals attains ℵ₀.
example (x : ℕ) : ¬ ∃ n : ℕ, #(ball x (n + 1 : ℝ)) = #ℕ := by
  rintro ⟨n, hn⟩
  have hf := (finite_ball_nat_succ_iff_proper_discrete x).2 ⟨inferInstance, inferInstance⟩ n
  have hlt := Cardinal.mk_lt_aleph0_iff.mpr (Set.finite_coe_iff.mpr hf)
  rw [hn, mk_nat] at hlt
  exact hlt.false

end BallCardinalitiesTest
