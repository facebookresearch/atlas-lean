/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.ProductCriterion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section

open Topology Function Set
open Topology.ProductCover

-- The obstruction counts non-simply-connected factors, not the size of the index type.
-- Three circles and countably many lines still have a simply connected covering space.
private abbrev B : Fin 3 ⊕ ℕ → Type := Sum.elim (fun _ ↦ AddCircle (1 : ℝ)) (fun _ ↦ ℝ)

private instance (i : Fin 3 ⊕ ℕ) : TopologicalSpace (B i) := by
  cases i with
  | inl j => exact inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ)))
  | inr j => exact inferInstanceAs (TopologicalSpace ℝ)

private instance (i : Fin 3 ⊕ ℕ) : PathConnectedSpace (B i) := by
  cases i with
  | inl j =>
    exact Function.Surjective.pathConnectedSpace (f := ((↑) : ℝ → AddCircle (1 : ℝ)))
      QuotientAddGroup.mk_surjective (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous
  | inr j => exact inferInstanceAs (PathConnectedSpace ℝ)

private instance (i : Fin 3 ⊕ ℕ) : LocallyPathConnectedSpace (B i) := by
  cases i with
  | inl j => exact (QuotientAddGroup.isQuotientMap_mk _).locallyPathConnectedSpace
  | inr j => exact inferInstanceAs (LocallyPathConnectedSpace ℝ)

example : ∃ (E : Type) (_ : TopologicalSpace E) (p : E → ∀ i, B i),
    SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Surjective p := by
  apply exists_simplyConnected_cover_iff.mpr
  constructor
  · intro i
    cases i with
    | inl j =>
      exact semilocallySimplyConnected_of_localHomeomorph
        (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph
        QuotientAddGroup.mk_surjective
    | inr j =>
      exact semilocallySimplyConnected_of_localHomeomorph
        (Homeomorph.refl ℝ).isLocalHomeomorph surjective_id
  · apply (Set.finite_range (Sum.inl : Fin 3 → Fin 3 ⊕ ℕ)).subset
    rintro (j | j) hj
    · exact ⟨j, rfl⟩
    · exact (hj (inferInstanceAs (SimplyConnectedSpace ℝ))).elim

-- For a finite torus the actual real coordinate projection has contractible total space.
example : IsCoveringMap (Pi.map fun _ : Fin 3 ↦ ((↑) : ℝ → AddCircle (1 : ℝ))) ∧
    Surjective (Pi.map fun _ : Fin 3 ↦ ((↑) : ℝ → AddCircle (1 : ℝ))) ∧
      ContractibleSpace (Fin 3 → ℝ) :=
  contractibleCover_pi _ (fun _ ↦ AddCircle.isCoveringMap_coe (1 : ℝ))
    (fun _ ↦ QuotientAddGroup.mk_surjective)
