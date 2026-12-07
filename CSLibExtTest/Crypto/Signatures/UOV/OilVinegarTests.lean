/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Signatures.UOV.OilVinegar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ReduceModChar

/-! Tests for oil-and-vinegar polynomials, the UOV 3.0 matrix `P⁽³⁾` and the fields of UOV. -/

namespace Cslib.Crypto.Signatures.UOV

open Matrix

section Maps

open MvPolynomial

-- One vinegar and one oil variable: `x₀ x₁` is an oil-and-vinegar polynomial.
example : IsOilVinegar (X (Sum.inl 0) * X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) :=
  (isOilVinegar_iff _).mpr ⟨fun _ _ => 0, fun _ _ => 1, by simp⟩

-- It vanishes on the oil subspace, at `(0, 5)`.
example : eval (Sum.elim 0 fun _ => 5)
    (X (Sum.inl 0) * X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) = 0 :=
  eval_eq_zero_of_mem_oilSubspace ((isOilVinegar_iff _).mpr ⟨fun _ _ => 0, fun _ _ => 1, by simp⟩)
    (mem_oilSubspace.mpr fun _ => rfl)

-- The oil–oil monomial `x₁²` is not an oil-and-vinegar polynomial: it is `1` at `(0, 1)`.
example : ¬ IsOilVinegar (X (Sum.inr 0) ^ 2 : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) := fun h => by
  have := eval_eq_zero_of_mem_oilSubspace h (x := Sum.elim 0 fun _ => 1)
    (mem_oilSubspace.mpr fun _ => rfl)
  simp at this

-- Key generation: every secret key `sk` is drawn with the same probability, `1 / #keys`,
-- together with its public map.
example {F : Type*} [Field F] [Fintype F] [DecidableEq F] {v o : ℕ}
    (sk : (Fin o → {f : MvPolynomial (Fin v ⊕ Fin o) F // IsOilVinegar f}) ×
      GL (Fin v ⊕ Fin o) F) :
    keyGen (publicMap (fun k => (sk.1 k).1) sk.2, sk) =
      (Nat.card ((Fin o → {f : MvPolynomial (Fin v ⊕ Fin o) F // IsOilVinegar f}) ×
        GL (Fin v ⊕ Fin o) F) : ENNReal)⁻¹ := by
  let := Fintype.ofFinite {f : MvPolynomial (Fin v ⊕ Fin o) F // IsOilVinegar f}
  rw [keyGen, PMF.map_apply, tsum_eq_single sk]
  · simp only [↓reduceIte]
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_eq_nat_card]
  · intro a ha
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (congrArg Prod.snd h).symm ha

-- Over `𝔽₂` with one vinegar and one oil variable, every key pair that it outputs has a public map
-- vanishing on its secret subspace.
example (k) (hk : k ∈ (keyGen (F := ZMod 2) (v := 1) (o := 1)).support) :
    ∀ x ∈ secretSubspace k.2.2, k.1 x = 0 :=
  eq_zero_of_mem_support_keyGen k hk

end Maps

-- `Upper` adds the entry below the diagonal to the one above it.
example : upper !![(1 : ℚ), 2; 3, 4] = !![1, 5; 0, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [upper]

-- One vinegar and one oil variable, `O = (2)`, `P⁽¹⁾ = (3)`, `P⁽²⁾ = (5)`:
-- `P⁽³⁾ = -(2 · 3 · 2) - 2 · 5 = -22`.
example : upper (-(!![(2 : ℚ)]ᵀ * !![3] * !![2]) - !![2]ᵀ * !![5]) = !![-22] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [upper, Matrix.mul_apply]

-- With `P⁽³⁾ = (-22)` the polynomial `3 x₀² + 5 x₀ x₁ - 22 x₁²` vanishes at `(2, 1)`, a point of
-- the column space of `(2, 1)ᵀ`.
example : (Sum.elim ![(2 : ℚ)] ![1]) ⬝ᵥ
    (Matrix.fromBlocks !![3] !![5] 0 !![-22] *ᵥ Sum.elim ![(2 : ℚ)] ![1]) = 0 := by
  have h3 : (!![(-22 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ).BlockTriangular id := fun i j h => by
    fin_cases i
    fin_cases j
    simp at h
  have hv := (eq_zero_on_oilSpace_iff_eq_upper !![(2 : ℚ)] !![3] !![5] h3).mpr (by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [upper, Matrix.mul_apply])
  exact hv _ (mem_oilSpace.mpr ⟨![1], by ext w; rcases w with i | i <;> fin_cases i <;> simp⟩)

-- Uniqueness needs upper-triangularity: with `O = 0` and `P⁽¹⁾ = P⁽²⁾ = 0`, the alternating
-- matrix `[[0, 1], [-1, 0]]` also makes the polynomial vanish on the oil space.
example : ∀ x ∈ oilSpace (0 : Matrix (Fin 1) (Fin 2) ℚ),
    x ⬝ᵥ (Matrix.fromBlocks 0 0 0 !![0, 1; -1, 0] *ᵥ x) = 0 := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_oilSpace.mp hx
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  ring

section Fields

open Polynomial

-- The two fields have 16 and 256 elements.
example : Nat.card F16 = 16 := irreducible_and_natCard_F16_F256.2.1

example : Nat.card F256 = 256 := irreducible_and_natCard_F16_F256.2.2.2

-- In `𝔽₁₆`, the class `α` of `X` satisfies `α⁴ = α + 1`, so `α (α³ + 1) = 1`.
example : (AdjoinRoot.root (X ^ 4 + X + 1 : (ZMod 2)[X]) : F16) *
    (AdjoinRoot.root (X ^ 4 + X + 1 : (ZMod 2)[X]) ^ 3 + 1) = 1 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk _), ← map_add, ← map_mul,
    AdjoinRoot.mk_eq_mk]
  exact ⟨1, by ring_nf; reduce_mod_char⟩

end Fields

end Cslib.Crypto.Signatures.UOV
