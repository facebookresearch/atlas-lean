/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SymbolicDynamics.FolnerPatternEntropy

/-!
# Tests of pattern sets

The pattern set of the empty set of configurations is empty, and every configuration of a set
restricts to one of its patterns.
-/

namespace MathlibExtTest.Dynamics.SymbolicDynamics.FolnerPatternEntropy

open Cslib.FolnerPatternEntropyWanted

example {G A : Type*} (E : Finset G) : patternSet (∅ : Set (G → A)) E = ∅ := by
  simp [patternSet]

example {G A : Type*} (X : Set (G → A)) (E : Finset G) {x : G → A} (hx : x ∈ X) :
    (fun e : ↥E => x e) ∈ patternSet X E :=
  ⟨x, hx, rfl⟩

end MathlibExtTest.Dynamics.SymbolicDynamics.FolnerPatternEntropy
