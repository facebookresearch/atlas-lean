/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormGame.ReducedSize

open MathlibExt.GameTheory MathlibExt.GameTheory.ExtensiveFormGame

-- With four observed branches there are sixteen distinguishable responses in thirteen nodes.
example : ∃ (I : Bool → Type) (A : ∀ i, I i → Type) (t : ExtensiveFormGame Bool I A)
    (π : Fin 4 → (Fin 4 → Bool) → ∀ i, PureStrategy A i),
    Nat.card t.Occurrence = 13 ∧
    Nat.card (Set.range fun s : Fin 4 → Bool => fun j => t.pureDistribution (π j s)) = 16 := by
  obtain ⟨I, A, t, π, h, _, _, _, k⟩ := ReducedSize.exponential_reduced_size 3
  exact ⟨I, A, t, π, h, k⟩
