/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnusedVariableBiclique
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {B V : Type*} [Fintype B] [Fintype V] (A : V → Finset B) (r : ℕ)
    (enough : 1 ≤ Fintype.card B) (inc : r * Fintype.card B ≤ ∑ v, (A v).card) :
    ∃ Q : Finset B, ∃ H : Finset V, Q.card = 1 ∧ H.card = r ∧ ∀ v ∈ H, Q ⊆ A v := by
  apply unused_variable_biclique A 1 r enough
  simpa using inc
