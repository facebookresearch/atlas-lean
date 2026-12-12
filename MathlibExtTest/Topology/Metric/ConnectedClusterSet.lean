/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Metric.ConnectedClusterSet
import Mathlib.Analysis.Complex.Basic

open Set Filter MathlibExt.Metric
open scoped Topology

-- Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.7, p. 143.
-- Bolzano–Weierstrass itself does not assume small jumps.
example {x : ℕ → ℂ} (hb : Bornology.IsBounded (range x)) :
    ∃ a : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  obtain ⟨a, _, φ, hφ, h⟩ := tendsto_subseq_of_bounded hb (fun n ↦ mem_range_self n)
  exact ⟨a, φ, hφ, h⟩

-- Two different subsequential limits force uncountably many for a bounded complex sequence
-- whose jumps vanish. The closed bounding set need not be connected.
example {x : ℕ → ℂ} (hb : Bornology.IsBounded (range x))
    (hs : Tendsto (fun n ↦ dist (x (n + 1)) (x n)) atTop (𝓝 0)) {a b : ℂ}
    (ha : MapClusterPt a atTop x) (hb' : MapClusterPt b atTop x) (hab : a ≠ b) :
    ¬{z | MapClusterPt z atTop x}.Countable := by
  intro hc
  obtain ⟨c, h⟩ := (countable_clusterSet_iff_tendsto_of_tendsto_step hb.isCompact_closure
    (.of_forall fun n ↦ subset_closure (mem_range_self n)) hs).mp hc
  have eq {z : ℂ} (hz : MapClusterPt z atTop x) : z = c := by
    obtain ⟨φ, hφ, hz'⟩ := hz.tendsto_subseq
    exact tendsto_nhds_unique hz' (h.comp hφ.tendsto_atTop)
  exact hab ((eq ha).trans (eq hb').symm)

-- A constant sequence gives nonempty connected limits and realizes the countable case.
example (p : ℝ) : let x := fun _ : ℕ ↦ p
    IsConnected {a | MapClusterPt a atTop x} ∧ {a | MapClusterPt a atTop x}.Countable := by
  let x := fun _ : ℕ ↦ p
  have hx : ∀ᶠ n in atTop, x n ∈ ({p} : Set ℝ) := .of_forall (fun _ ↦ rfl)
  have hs : Tendsto (fun n ↦ dist (x (n + 1)) (x n)) atTop (𝓝 0) := by simp [x]
  exact ⟨(compact_connected_clusterSet_of_tendsto_step isCompact_singleton hx hs).2,
    (countable_clusterSet_iff_tendsto_of_tendsto_step isCompact_singleton hx hs).mpr
      ⟨p, tendsto_const_nhds⟩⟩
