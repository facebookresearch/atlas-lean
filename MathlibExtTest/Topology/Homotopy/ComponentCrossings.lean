/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.ComponentCrossings
import Mathlib.GroupTheory.FreeGroup.Reduce

open SuspensionBasis Set

-- If the overlap has two path components, the union is infinite cyclic even if
-- the chosen start and finish points are outside the overlap.
example {X : Type} [TopologicalSpace X] (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
    (cover : U ∪ V = univ) [SimplyConnectedSpace U] [SimplyConnectedSpace V] (s : U) (n : V)
    (side : ↥(U ∩ V) → Bool) (r : Bool → ↥(U ∩ V)) (hr : ∀ i, side (r i) = i)
    (hs : ∀ a b, side a = side b ↔ Joined a b) :
    Nonempty (FundamentalGroup X s.val ≃* Multiplicative ℤ) := by
  obtain ⟨e, _⟩ := crossing_basis U V hu hv cover s n side r hr hs false
  let _ : Unique {b : Bool // b ≠ false} := ⟨⟨⟨true, by decide⟩⟩, by
    rintro ⟨(_ | _), h⟩ <;> first | rfl | exact (h rfl).elim⟩
  exact ⟨e.symm.trans FreeGroup.mulEquivIntOfUnique⟩
