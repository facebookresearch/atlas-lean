/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.Holant

/-!
# Tests for Holant problems and planar matchgates

`ExactOne` is `1` on a single true variable and `0` when no variable is true, and each
`exactOne n` is an `ExactOne` signature. The apex extension keeps the edges of the graph and
joins the new vertex exactly to the chosen vertices. The empty signature grid has Holant
value `1`.
-/

namespace Cslib.Complexity.HolantTests

open Cslib.Complexity.Holant

private theorem exactOne_single_true : exactOne 1 (fun _ => true) = 1 := by
  simp [exactOne]

private theorem exactOne_all_false (n : ℕ) : exactOne n (fun _ => false) = 0 := by
  simp [exactOne]

private theorem exactOne_mem_exactOneSignatures (n : ℕ) :
    (⟨n, exactOne n⟩ : Signature) ∈ exactOneSignatures :=
  ⟨n, rfl⟩

private theorem withApex_adj_some {V : Type*} (G : SimpleGraph V) (X : Set V) (v w : V) :
    (withApex G X).Adj (some v) (some w) ↔ G.Adj v w := by
  simp only [withApex, SimpleGraph.fromRel_adj, ne_eq, Option.some.injEq]
  exact ⟨fun ⟨_, h⟩ => h.elim id fun h' => h'.symm, fun h => ⟨h.ne, Or.inl h⟩⟩

private theorem withApex_adj_none_some {V : Type*} (G : SimpleGraph V) (X : Set V) (w : V) :
    (withApex G X).Adj none (some w) ↔ w ∈ X := by
  simp [withApex]

/-- The signature grid with no vertices and no edges. -/
private def emptyGrid : SignatureGrid Empty Empty where
  deg := fun v => v.elim
  incident := fun v => v.elim
  two_ends := fun e => e.elim
  signature := fun v => v.elim

private theorem holant_emptyGrid : emptyGrid.holant = 1 := by
  simp [SignatureGrid.holant]

end Cslib.Complexity.HolantTests
