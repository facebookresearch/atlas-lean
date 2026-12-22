/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourClassPairingProfile
import Mathlib.Tactic

open MathlibExt.Combinatorics Finset
open scoped BigOperators

example : let k := 2
    let E := fun j => {s : Finset (Fin k) // s.card=j}
    let M := fun j => (a : E j) × (b : E j) × (c : E j) × (d : E j) ×
      (a.val ≃ b.val) × (c.val ≃ d.val) ×
      ((↥(a.valᶜ) ⊕ ↥(b.valᶜ)) ≃ (↥(c.valᶜ) ⊕ ↥(d.valᶜ)))
    (∑ j∈range 3,Nat.card (M j))=60 := by
  intro k E M
  have card j := (four_class_pairing_profile k).2.1 j
  change ∀ j : ℕ, Nat.card (M j)=k.choose j^4 * (j.factorial)^2 * (2*(k-j)).factorial at card
  simp_rw [card]; rfl
