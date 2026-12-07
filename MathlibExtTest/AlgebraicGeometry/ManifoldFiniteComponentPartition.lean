/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldFiniteComponentPartition
import MathlibExt.AlgebraicGeometry.ManifoldComponentModuleMapsNativeComponentModuleAssemblyIsIso

/-!
# Tests for the finite manifold component partition
-/

noncomputable section

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry
open KahlerClassGeometry HolomorphicSheafHiggsModels ManifoldComponentModuleMaps
open scoped Manifold ContDiff

section
variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]

-- The piece covering a point is its maximal connected subset, not merely a connected open.
example (x : M) : ∃ i, ((native_manifold_finite_component_partition n M).component i : Set M) =
    connectedComponent x := by
  let P := native_manifold_finite_component_partition n M
  obtain ⟨i, hx⟩ := P.covers x
  have hc : IsClopen (P.component i : Set M) := ⟨P.closed i, (P.component i).isOpen⟩
  exact ⟨i, Set.Subset.antisymm ((P.connected i).isPreconnected.subset_connectedComponent hx)
    (hc.connectedComponent_subset hx)⟩

-- The constructed partition feeds the existing sheaf assembly map without an extra partition input.
example [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
    (E : HolomorphicModules (n := n) (M := M)) :
    IsIso (componentAssemblyUnit (n := n) (native_manifold_finite_component_partition n M) E) :=
  native_component_module_assembly_isIso _ E
end

section
local instance : ChartedSpace (Coordinates 0) Empty := ChartedSpace.empty _ _

example : (native_manifold_finite_component_partition 0 Empty).count = 0 := by
  have : IsEmpty (ConnectedComponents Empty) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  exact Nat.card_of_isEmpty
end

section
local instance : ChartedSpace (Coordinates 0) (Fin 2) := ChartedSpace.ofDiscreteTopology
local instance : IsManifold 𝓘(ℝ, Coordinates 0) ∞ (Fin 2) := IsManifold.of_discreteTopology _

-- A disconnected compact zero-dimensional manifold has two pieces, not one universal piece.
example : (native_manifold_finite_component_partition 0 (Fin 2)).count = 2 := by
  let e : Fin 2 ≃ ConnectedComponents (Fin 2) := Equiv.ofBijective ConnectedComponents.mk
    ⟨fun x y h => by
      simpa [connectedComponent_eq_singleton] using ConnectedComponents.coe_eq_coe'.mp h,
      ConnectedComponents.surjective_coe⟩
  exact (Nat.card_congr e.symm).trans (Nat.card_fin 2)
end
