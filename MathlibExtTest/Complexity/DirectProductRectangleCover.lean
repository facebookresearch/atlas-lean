/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DirectProductRectangleCover

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (f : Bool → Bool → Bool) (A B : Fin 4 → Finset (Fin 2 → Bool)) (v : Fin 4 → Fin 2 → Bool)
    (h : ∀ x y, ∃ i, x ∈ A i ∧ y ∈ B i)
    (mono : ∀ j, ∀ x ∈ A j, ∀ y ∈ B j, ∀ l, f (x l) (y l) = v j l) :
    ∃ G : Finset (Fin 4 × Fin 2), G.card ≤ 4 ∧
      ∀ x y, ∃ p ∈ G, x ∈ (A p.1).image (· p.2) ∧ y ∈ (B p.1).image (· p.2) := by
  obtain ⟨G,sz,ok,_⟩ := direct_product_rectangle_cover (b := 2) (t := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) f A B v h mono
  exact ⟨G,sz,ok⟩
