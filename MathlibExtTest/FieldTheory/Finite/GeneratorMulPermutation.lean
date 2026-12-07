/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.FieldTheory.Finite.GeneratorMulPermutation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Tests for the cyclic linear permutation of `GF(2ⁿ)`

As an illustration for `n = 2`: in the basis `1, ω` of `GF(4)`, where `ω² = ω + 1`, multiplication
by the generator `ω` has the matrix `!![0, 1; 1, 1]`, the companion matrix of `X² + X + 1`; the
tests check this matrix, which they do not derive from `GaloisField 2 2`. It fixes `0`, permutes the
three nonzero vectors of `𝔽₂²` in one cycle, and is the product of two transvections, that is, a
circuit of two controlled-NOT gates. The theorem gives, for `GaloisField 2 2` itself, a list of at
most `8` transvections. The hypothesis `2 ≤ n` cannot be dropped: `GF(2)` has a single nonzero
element, so no `𝔽₂`-linear permutation of it is a cycle.
-/

open Matrix Matrix.TransvectionStruct
open MathlibExt.FieldTheory.Finite.GeneratorMulPermutation

namespace MathlibExtTest.FieldTheory.Finite.GeneratorMulPermutation

/-- As an illustration, the matrix of multiplication by `ω` in the basis `1, ω` of `GF(4)`, where
`ω² = ω + 1`; it is not derived from `GaloisField 2 2` here. -/
private def omegaMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

-- Two controlled-NOT gates, computed entry by entry.
example : omegaMatrix = (([⟨0, 1, by decide, 1⟩, ⟨1, 0, by decide, 1⟩] :
    List (TransvectionStruct (Fin 2) (ZMod 2))).map toMatrix).prod := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

-- It fixes `0` and cycles `(1, 0) ↦ (0, 1) ↦ (1, 1) ↦ (1, 0)`.
example : omegaMatrix *ᵥ ![0, 0] = ![0, 0] ∧ omegaMatrix *ᵥ ![1, 0] = ![0, 1] ∧
    omegaMatrix *ᵥ ![0, 1] = ![1, 1] ∧ omegaMatrix *ᵥ ![1, 1] = ![1, 0] := by
  decide +kernel

-- For `GF(4)` the theorem gives at most `2 * 2 ^ 2 = 8` transvections.
example : ∃ (L : GaloisField 2 2 ≃ₗ[ZMod 2] GaloisField 2 2)
    (b : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2))
    (T : List (TransvectionStruct (Fin 2) (ZMod 2))),
    Equiv.Perm.IsCycle L.toEquiv ∧
      LinearMap.toMatrix b b L.toLinearMap = (T.map toMatrix).prod ∧ T.length ≤ 8 := by
  obtain ⟨L, b, T, -, hcycle, -, hT, hlen⟩ := exists_linear_isCycle_perm_transvecCount 2 le_rfl
  exact ⟨L, b, T, hcycle, hT, hlen⟩

-- `2 ≤ n` cannot be dropped: every `𝔽₂`-linear permutation of `GF(2)` is the identity.
example (L : GaloisField 2 1 ≃ₗ[ZMod 2] GaloisField 2 1) : ¬ Equiv.Perm.IsCycle L.toEquiv := by
  have hunits : Nat.card (GaloisField 2 1)ˣ = 1 := by
    rw [Nat.card_units, GaloisField.card 2 1 one_ne_zero]
    norm_num
  have hsub : Subsingleton (GaloisField 2 1)ˣ := (Nat.card_eq_one_iff_unique.mp hunits).1
  have hone (x : GaloisField 2 1) (hx : x ≠ 0) : x = 1 :=
    congrArg Units.val (Subsingleton.elim (Units.mk0 x hx) 1)
  rintro ⟨x, hx, -⟩
  by_cases h0 : x = 0
  · exact hx (by simp [h0])
  · have hLx : L x ≠ 0 := by simpa using h0
    exact hx (by rw [LinearEquiv.coe_toEquiv, hone _ hLx, hone _ h0])

end MathlibExtTest.FieldTheory.Finite.GeneratorMulPermutation
