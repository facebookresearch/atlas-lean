/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ManifoldComponentModuleMaps

/-!
# The connected components used for sheaf assembly

The quotient map to `ConnectedComponents M` has the connected components as its fibers.
For a compact manifold its target is finite and discrete, so these fibers are the clopen
pieces on which to restrict holomorphic sheaves and their Higgs operators.
-/

open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldComponentModuleMaps
open scoped Manifold ContDiff

/-- The finite partition of a compact manifold by its connected components. Only their
numbering is chosen; the piece indexed by each quotient point is its entire fiber. -/
@[expose] public noncomputable def native_manifold_finite_component_partition (n : ℕ) (M : Type)
    [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] :
    FiniteComponentPartition (M := M) := by
  letI := ChartedSpace.locallyConnectedSpace (Coordinates n) M
  let e := Finite.equivFin (ConnectedComponents M)
  refine {
    count := Nat.card (ConnectedComponents M)
    component := fun i => ⟨ConnectedComponents.mk ⁻¹' {e.symm i},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
    connected := ?_
    closed := fun _ => isClosed_singleton.preimage ConnectedComponents.continuous_coe
    disjoint := fun _ _ h => (Set.disjoint_singleton.mpr (e.symm.injective.ne h)).preimage _
    covers := fun x => ⟨e (ConnectedComponents.mk x), (e.symm_apply_apply _).symm⟩ }
  intro i
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e.symm i)
  change IsConnected (ConnectedComponents.mk ⁻¹' {e.symm i})
  rw [← hx, connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent
