/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.JacobiSum.CubicCharacter
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.NormNum.Prime

open NumberField MetaMathlibExt

namespace JacobiSumCubicCharacterTest

instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The general identity on `ZMod 7`. -/
example (χ : MulChar (ZMod 7) ℂ) (hχ : χ ≠ 1) :
    jacobiSum ((quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)) χ =
      χ 4 * jacobiSum χ χ :=
  jacobiSum_quadraticChar_eq_mul_jacobiSum_self (by rw [ZMod.ringChar_zmod_n]; decide) hχ

/-- Over the field with `25` elements, every cubic character has `J(φ, χ) = 5`. -/
example [Fintype (GaloisField 5 2)] [DecidableEq (GaloisField 5 2)]
    (χ : MulChar (GaloisField 5 2) ℂ) (h3 : χ ^ 3 = 1) (h1 : χ ≠ 1) :
    jacobiSum ((quadraticChar (GaloisField 5 2)).ringHomComp (Int.castRingHom ℂ)) χ = 5 := by
  have hcard : Fintype.card (GaloisField 5 2) = 5 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 2 (by norm_num)]
  exact_mod_cast jacobiSum_quadraticChar_cubicChar_card_sq 5 (by norm_num) (by norm_num)
    (by norm_num) (GaloisField 5 2) hcard χ h3 h1

/-- Cubic characters of the field with `25` elements exist, so the statement is not vacuous. -/
example : ∃ χ : MulChar (GaloisField 5 2) ℂ, χ ^ 3 = 1 ∧ χ ≠ 1 := by
  classical
  let _ : Fintype (GaloisField 5 2) := Fintype.ofFinite _
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (GaloisField 5 2) (n := 3)
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card 5 2 (by norm_num)]; norm_num)
    (Complex.isPrimitiveRoot_exp 3 (by norm_num))
  refine ⟨χ, hχ ▸ pow_orderOf_eq_one χ, fun h ↦ ?_⟩
  rw [h, orderOf_one] at hχ
  exact absurd hχ (by norm_num)

/-- The second identity of the cubic-residue statement, as used: `J(χ, χ) = -μ`. -/
example (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] (μ : 𝓞 K)
    (hμ : (3 : 𝓞 K) ∣ μ - 1) (p : ℕ) [Fact p.Prime] (hN : Algebra.norm ℤ μ = p)
    (χ : MulChar (ZMod p) (𝓞 K)) (hχ : ∀ t : ℤ, μ ∣ (t : 𝓞 K) ^ ((p - 1) / 3) - χ t) :
    jacobiSum χ χ = -μ :=
  (jacobiSum_quadraticChar_cubicResidueChar K μ hμ p hN χ hχ).2

end JacobiSumCubicCharacterTest
