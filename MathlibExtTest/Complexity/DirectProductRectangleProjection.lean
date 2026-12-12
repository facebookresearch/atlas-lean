/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DirectProductRectangleProjection

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

-- For one copy the powered estimate reduces to the ordinary averaging bound.
example {X Y I : Type*} [Fintype I] [Nonempty I] [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (f : X → Y → Bool) (A : I → Finset (Fin 1 → X))
    (B : I → Finset (Fin 1 → Y)) (out : I → Fin 1 → Bool)
    (cover : ∀ z : Fin 1 → S, ∃ r, (fun i => (z i).val.1) ∈ A r ∧ (fun i => (z i).val.2) ∈ B r)
    (mono : ∀ r, ∀ x ∈ A r, ∀ y ∈ B r, ∀ i, f (x i) (y i) = out r i) :
    ∃ (U : Finset X) (V : Finset Y) (b : Bool), (∀ x ∈ U, ∀ y ∈ V, f x y = b) ∧
      S.card ≤ Fintype.card I * (S.filter (fun z => z.1 ∈ U ∧ z.2 ∈ V)).card := by
  simpa using large_monochromatic_projection (by decide : 0 < 1) S f A B out cover mono
