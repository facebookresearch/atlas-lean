/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductSelectionMessages
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example : ∃ book : Fin 4 → Fin 2 → Fin 3, ∀ A : Fin 2 → Finset (Fin 3),
    (∀ i, (A i).card = 2) → ∃ j, ∀ i, book j i ∈ A i :=
  product_selection_messages 3 2 2 4 (by decide)
