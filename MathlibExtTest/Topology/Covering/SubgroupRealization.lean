/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.SubgroupRealization
import MathlibExt.Topology.Covering.NumberOfSheets

open FundamentalGroup Function

universe u

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] (x : X) (H : Subgroup (FundamentalGroup X x))

-- Detect membership in the specified subgroup by lifting loops to the chosen fibre point.
example : ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E, X)) (a : p ⁻¹' {x})
    (hp : IsCoveringMap p), ∀ γ : FundamentalGroup X x, hp.monodromy γ.asHom a = a ↔ γ ∈ H := by
  obtain ⟨E, tE, _, p, e, he, hp, _, hH⟩ := UniversalCover.exists_coveringMap_range_eq x H
  let a : p ⁻¹' {x} := ⟨e, he⟩
  refine ⟨E, tE, p, a, hp, fun γ ↦ ?_⟩
  rw [← hH]
  exact (hp.mem_range_mapOfEq_iff_monodromy_eq a γ).symm

-- The fibre realizes the whole coset set, even when the index is infinite and the subgroup
-- is not normal. This uses path-connectedness of the total space, not just surjectivity.
example : ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E, X)), IsCoveringMap p ∧
    Nonempty ((FundamentalGroup X x ⧸ H) ≃ p ⁻¹' {x}) := by
  obtain ⟨E, tE, hpc, p, e, he, hp, _, hH⟩ := UniversalCover.exists_coveringMap_range_eq x H
  refine ⟨E, tE, p, hp, ?_⟩
  rw [← hH]
  exact ⟨hp.quotientRangeEquivFiber (⟨e, he⟩ : p ⁻¹' {x})⟩
