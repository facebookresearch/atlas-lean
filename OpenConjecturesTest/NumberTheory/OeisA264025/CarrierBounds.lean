/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA264025.Statement
public import Mathlib.Tactic

@[expose] public section

namespace OpenConjecturesTest.NumberTheory.OeisA264025.CarrierBounds

/-- Every representation index has a uniform finite bound. -/
theorem representationBounds (n x y z : ℕ)
    (h : x ^ 2 + y * (2 * y + 1) + z * (z + 1) / 2 = n) :
    x < 2 * n + 2 ∧ y < 2 * n + 2 ∧ z < 2 * n + 2 := by
  have ht : z * (z + 1) / 2 < n + 1 := by omega
  have hz : z * (z + 1) < (n + 1) * 2 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).mp ht
  have hx : x ^ 2 ≤ n := by omega
  have hy : y * (2 * y + 1) ≤ n := by omega
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Nat.card is applied to a genuinely finite representation carrier. -/
theorem representationCarrierFinite (n : ℕ) :
    Finite {p : ℕ × ℕ × ℕ // p.1 ^ 2 + p.2.1 * (2 * p.2.1 + 1) +
      p.2.2 * (p.2.2 + 1) / 2 = n ∧ (Nat.Prime p.2.2 ∨ Nat.Prime (p.2.2 + 1))} := by
  let f (p : {p : ℕ × ℕ × ℕ // p.1 ^ 2 + p.2.1 * (2 * p.2.1 + 1) +
      p.2.2 * (p.2.2 + 1) / 2 = n ∧ (Nat.Prime p.2.2 ∨ Nat.Prime (p.2.2 + 1))}) :
      Fin (2 * n + 2) × Fin (2 * n + 2) × Fin (2 * n + 2) :=
    let hb := representationBounds n p.val.1 p.val.2.1 p.val.2.2 p.property.1
    (⟨p.val.1, hb.1⟩, ⟨p.val.2.1, hb.2.1⟩, ⟨p.val.2.2, hb.2.2⟩)
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  have hx := congrArg (fun p => p.1.val) h
  have hy := congrArg (fun p => p.2.1.val) h
  have hz := congrArg (fun p => p.2.2.val) h
  exact Prod.ext hx (Prod.ext hy hz)

end OpenConjecturesTest.NumberTheory.OeisA264025.CarrierBounds
