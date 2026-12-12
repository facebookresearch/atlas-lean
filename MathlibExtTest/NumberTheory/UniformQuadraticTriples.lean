/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UniformQuadraticTriples

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- Among the eight valid centers modulo eleven, the alternating (+,−,+) pattern occurs once.
example : let χ := quadraticChar (ZMod 11)
    (Finset.univ.filter fun x : ZMod 11 ↦ (χ (x - 1), χ x, χ (x + 1)) = (1, -1, 1)).card = 1 :=
  ZMod.card_consecutive_quadratic_triples 11 (by decide) 1 (-1) 1 (Or.inl rfl) (Or.inr rfl)
    (Or.inl rfl)

-- At the endpoint p=3 there are no valid centers.
example : let χ := quadraticChar (ZMod 3)
    (Finset.univ.filter fun x : ZMod 3 ↦ (χ (x - 1), χ x, χ (x + 1)) = (1, 1, 1)).card = 0 :=
  ZMod.card_consecutive_quadratic_triples 3 (by decide) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
