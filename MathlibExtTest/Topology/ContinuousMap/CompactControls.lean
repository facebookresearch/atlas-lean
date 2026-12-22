/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.CompactControls
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Cofinality cannot be replaced by covering, or local character by global countability -/

open ContinuousMap.CompactControls Set Filter Topology TopologicalSpace OnePoint
namespace CompactControlsTest

-- Even if a sequence of compact sets covers ℚ, one compact set can escape every term.
-- The witnesses can form a sequence converging to any *prescribed* rational q.
example (K : ℕ → Compacts ℚ) (q : ℚ) : ∃ u : ℕ → ℚ, Tendsto u atTop (𝓝 q) ∧
    IsCompact (insert q (range u)) ∧ (∀ n, u n ∉ K n) ∧ ∀ n, ¬ insert q (range u) ⊆ K n := by
  have pick (n : ℕ) : ∃ x : ℚ, x ∉ K n ∧ dist x q < 1 / ((n : ℝ) + 1) :=
    (Rat.dense_compl_compact (K n).isCompact).inter_nhds_nonempty
      (Metric.ball_mem_nhds q (by positivity))
  choose u hK hu using pick
  have h : Tendsto u atTop (𝓝 q) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hu n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ⟨u, h, h.isCompact_insert_range, hK, fun n hn => hK n (hn (Or.inr (mem_range_self n)))⟩

-- In contrast with the compact domain [0,1] from the pointwise comparison, on ℚ the
-- pointwise space is first countable, but it cannot be homeomorphic to the compact-open space.
example : ¬ Nonempty (C(ℚ, unitInterval) ≃ₜ {f : ℚ → unitInterval // Continuous f}) := by
  rintro ⟨e⟩
  have := rational_contrast.1
  have := e.isEmbedding.firstCountableTopology
  exact rational_contrast.2.1 inferInstance

-- One-point extension of an uncountable discrete space D: its own point at infinity has
-- no countable base; the *new* infinity added to the now compact space has one. The mapping
-- space on the compact domain is metrizable although the domain itself is not first countable.
example (D : Type*) [TopologicalSpace D] [DiscreteTopology D] [Uncountable D] :
    ¬ FirstCountableTopology (OnePoint D) ∧ MetrizableSpace C(OnePoint D, unitInterval) ∧
      (𝓝 (∞ : OnePoint (OnePoint D))).IsCountablyGenerated := by
  have hbad : ¬ ∃ K : ℕ → Compacts D, IsCofinal (range K) := by
    rintro ⟨K, hK⟩
    have hcount : (⋃ n, (K n : Set D)).Countable :=
      countable_iUnion fun n => (isCompact_iff_finite.mp (K n).isCompact).countable
    have he : (⋃ n, (K n : Set D)) = univ := eq_univ_of_forall fun x => by
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hK {x}
      exact mem_iUnion.mpr ⟨n, hn (by simp)⟩
    exact not_countable (countable_univ_iff.mp (he ▸ hcount))
  have : WeaklyLocallyCompactSpace D :=
    ⟨fun x => ⟨{x}, isCompact_singleton, (isOpen_discrete _).mem_nhds rfl⟩⟩
  have : T4Space (OnePoint D) := inferInstance
  have good : ∃ K : ℕ → Compacts (OnePoint D), IsCofinal (range K) :=
    ⟨fun _ => ⊤, fun L => ⟨⊤, ⟨0, rfl⟩, le_top⟩⟩
  exact ⟨fun h => hbad (at_zero_iff.mp (at_zero_iff_at_infty.mpr inferInstance)),
    metrizable_iff.mpr good, at_zero_iff_at_infty.mp (at_zero_iff.mpr good)⟩

end CompactControlsTest
