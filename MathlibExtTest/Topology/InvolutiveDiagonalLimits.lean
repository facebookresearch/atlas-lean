/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.InvolutiveDiagonalLimits

open Filter Function MathlibExt.DoubleSequence
open scoped Topology

-- Testing all permutations is equivalent as well; sufficiency uses only the involutions.
example {X : Type*} [TopologicalSpace X] (u : ℕ × ℕ → X) (L : X) :
    Tendsto u (atTop ×ˢ atTop) (𝓝 L) ↔
      ∀ σ : Equiv.Perm ℕ, Tendsto (fun i ↦ u (i, σ i)) atTop (𝓝 L) := by
  constructor
  · intro h σ
    have hσ : Tendsto σ atTop atTop := Nat.cofinite_eq_atTop ▸ σ.injective.tendsto_cofinite
    exact h.comp (tendsto_id.prodMk hσ)
  · exact fun h ↦ (tendsto_joint_iff_involutive_diagonals u L).mpr fun σ _ ↦ h σ

-- The ordinary diagonal and every fixed translation of it can all miss a bad involution.
example : ∃ u : ℕ × ℕ → ℝ, (∀ k, ∀ᶠ i in atTop, u (i, i + k) = 0) ∧
    ∃ σ : Equiv.Perm ℕ, Involutive σ ∧ ¬Tendsto (fun i ↦ u (i, σ i)) atTop (𝓝 0) := by
  obtain ⟨u, _, _, _, hg, hbad⟩ :=
    exists_zero_one_evading_countably_many_diagonals (fun k i ↦ i + k)
  refine ⟨u, hg, ?_⟩
  by_contra! hall
  exact hbad ((tendsto_joint_iff_involutive_diagonals u 0).mpr hall)

-- Even when rows and columns have the same iterated limit, the joint limit need not follow.
example : ∃ u : ℕ × ℕ → ℝ, (∀ i, Tendsto (fun j ↦ u (i,j)) atTop (𝓝 0)) ∧
    (∀ j, Tendsto (fun i ↦ u (i,j)) atTop (𝓝 0)) ∧ ¬Tendsto u (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨u, _, hr, hc, _, hbad⟩ := exists_zero_one_evading_countably_many_diagonals (fun _ i ↦ i)
  exact ⟨u, fun i ↦ tendsto_const_nhds.congr' ((hr i).mono fun _ h ↦ h.symm),
    fun j ↦ tendsto_const_nhds.congr' ((hc j).mono fun _ h ↦ h.symm), hbad⟩
