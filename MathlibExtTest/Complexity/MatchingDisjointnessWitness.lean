/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MatchingDisjointnessWitness

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

-- For disjoint input sets the special edge is the unique missing matching edge.
example (m : ℕ) : ∃ (E : Finset (Fin m) → Option (Fin m) → Finset ((Fin m × Fin 3) ⊕ Bool))
    (C : Finset (Fin m) → Finset ((Fin m × Fin 3) ⊕ Bool)),
    ∀ X Y, Disjoint X Y → ∀ i, (Disjoint (E X i) (C Y) ↔ i = none) := by
  obtain ⟨E,C,_,_,_,missing⟩ := matching_disjointness_witness_gadget m
  exact ⟨E,C,fun X Y h i => by simpa [Finset.disjoint_iff_inter_eq_empty.mp h] using missing X Y i⟩
