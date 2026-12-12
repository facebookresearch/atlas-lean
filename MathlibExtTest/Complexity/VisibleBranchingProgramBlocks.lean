/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.VisibleBranchingProgramBlocks

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {V P : Type*} (start : Fin 8) (owner : V → P) (sp : Fin 3 → P)
    (B : Fin 3 → List ((Fin 8 → V) × (Fin 8 → Bool → Fin 8)))
    (ok : ∀ j, ∀ l ∈ B j, ∀ s, owner (l.1 s) ≠ sp j) :=
  visible_block_simulation (b := 3) start (by decide) owner sp B ok
