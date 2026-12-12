/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneCoverRankHalving

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (f : Bool → Bool → Bool) (A B : Fin 3 → Finset Bool)
    (cov : ∀ x y, f x y = true ↔ ∃ i, x ∈ A i ∧ y ∈ B i) :
    ∃ P : Protocol Bool Bool, P.Computes f ∧ P.depth ≤ 8 := by
  apply one_cover_rank_protocol (d := 2) (e := 2) f A B cov (by decide)
  exact Or.inl ((Matrix.rank_le_card_width _).trans_lt (by decide))
