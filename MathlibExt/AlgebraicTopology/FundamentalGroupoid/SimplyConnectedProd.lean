/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Topology.Homotopy.Product

/-!
# Products of simply connected spaces

The product of two simply connected topological spaces is simply connected. Path-connectedness
of the product is inherited from the factors, and a homotopy between two paths in the product is
assembled from homotopies in each factor.

## Main results

* `SimplyConnectedSpace.prod`: the instance for `X × Y`.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 1.12 (the fundamental group of a product).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

/-- **A product of simply connected spaces is simply connected.** If `X` and `Y` are simply
connected topological spaces, then so is `X × Y`. -/
instance SimplyConnectedSpace.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨inferInstance, fun p₁ p₂ ↦ ?_⟩
  obtain ⟨h₁⟩ := SimplyConnectedSpace.paths_homotopic (p₁.map continuous_fst)
    (p₂.map continuous_fst)
  obtain ⟨h₂⟩ := SimplyConnectedSpace.paths_homotopic (p₁.map continuous_snd)
    (p₂.map continuous_snd)
  have e₁ : (p₁.map continuous_fst).prod (p₁.map continuous_snd) = p₁ := by
    ext t <;> simp [Path.prod]
  have e₂ : (p₂.map continuous_fst).prod (p₂.map continuous_snd) = p₂ := by
    ext t <;> simp [Path.prod]
  have h := Path.Homotopic.prodHomotopy h₁ h₂
  rw [e₁, e₂] at h
  exact ⟨h⟩
