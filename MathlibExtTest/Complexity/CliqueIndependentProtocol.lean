/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CliqueIndependentProtocol
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (G : SimpleGraph (Fin 7)) :
    ∃ P : Protocol {A : Finset (Fin 7) // G.IsClique (A : Set (Fin 7))}
        {B : Finset (Fin 7) // Gᶜ.IsClique (B : Set (Fin 7))},
      P.depth ≤ 23 ∧ ∀ A B, (P.eval A B = true ↔ ∃ v ∈ A.val, v ∈ B.val) := by
  obtain ⟨P,depth,run⟩ := clique_independent_protocol G 3 3 (by decide) (by decide)
  exact ⟨P,by norm_num at depth; exact depth,fun A B => by rw [run]; simp⟩
