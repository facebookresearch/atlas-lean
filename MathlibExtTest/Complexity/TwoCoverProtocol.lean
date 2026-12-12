/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoCoverProtocol
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {X Y : Type} [Finite X] [Finite Y] (f : X → Y → Bool)
    (A : Fin 3 → Finset X) (B : Fin 3 → Finset Y) (C : Fin 7 → Finset X) (D : Fin 7 → Finset Y)
    (z : ∀ x y, f x y = false ↔ ∃ i, x ∈ A i ∧ y ∈ B i)
    (o : ∀ x y, f x y = true ↔ ∃ i, x ∈ C i ∧ y ∈ D i) :
    ∃ P : Protocol X Y, P.Computes f ∧ P.depth ≤ 12 :=
  two_cover_protocol (e := 2) (d := 3) f A B C D z o (by decide) (by decide)
