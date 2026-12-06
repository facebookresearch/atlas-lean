/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Analysis.CStarAlgebra.Module.StandardEquiv
public import Mathlib.Tactic.NormNum

/-!
# Concrete completed standard-coordinate equivalences

Swapping the two coordinates exchanges `i` and `2`. The sum unitary sends a left-index single
only to the first factor and a right-index single only to the second factor. The actual
countable double-module unitary puts those two singles at coordinates `0` and `1`.
All completed modules and sum norms are the public standard-module constructions.
-/

noncomputable section
open scoped CStarAlgebra CStarModule.Right RightActions
open CStarModule CStarModule.Right CStarModule.Right.Standard

namespace MathlibExtTest.StandardEquivCoordinates

local instance : PartialOrder ℂᵐᵒᵖ := CStarAlgebra.spectralOrder ℂᵐᵒᵖ
local instance : StarOrderedRing ℂᵐᵒᵖ := CStarAlgebra.spectralOrderedRing ℂᵐᵒᵖ

private abbrev swap : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
private def vector : Standard ℂ (Fin 2) :=
  single (B := ℂ) (0 : Fin 2) Complex.I + single (B := ℂ) (1 : Fin 2) 2

example :
    coord (0 : Fin 2) (reindexUnitary (B := ℂ) swap vector) = 2 ∧
      coord (1 : Fin 2) (reindexUnitary (B := ℂ) swap vector) = Complex.I := by
  constructor <;>
    simp [coord_reindexUnitary, vector, swap,
      coord_single_ne (show (0 : Fin 2) ≠ 1 by decide),
      coord_single_ne (show (1 : Fin 2) ≠ 0 by decide)]

example : reindexUnitary (B := ℂ) swap vector ≠ vector := by
  intro h
  have hv := congrArg (coord (0 : Fin 2)) h
  norm_num [coord_reindexUnitary, vector, swap,
    coord_single_ne (show (0 : Fin 2) ≠ 1 by decide),
    coord_single_ne (show (1 : Fin 2) ≠ 0 by decide)] at hv
  have hRe := congrArg Complex.re hv
  norm_num at hRe

private def leftSingle : Standard ℂ (Fin 1 ⊕ Fin 1) :=
  single (B := ℂ) (Sum.inl (0 : Fin 1)) Complex.I

private def rightSingle : Standard ℂ (Fin 1 ⊕ Fin 1) :=
  single (B := ℂ) (Sum.inr (0 : Fin 1)) 2

example :
    coord (0 : Fin 1) (sumUnitary (B := ℂ) (ι := Fin 1) (κ := Fin 1) leftSingle).1 =
      Complex.I ∧
    coord (0 : Fin 1) (sumUnitary (B := ℂ) (ι := Fin 1) (κ := Fin 1) leftSingle).2 = 0 := by
  constructor
  · change coord (0 : Fin 1)
      (sumLinearIsometryEquiv (B := ℂ) (ι := Fin 1) (κ := Fin 1) leftSingle).1 = _
    rw [coord_sumLinearIsometryEquiv_inl]
    simp [leftSingle]
  · change coord (0 : Fin 1)
      (sumLinearIsometryEquiv (B := ℂ) (ι := Fin 1) (κ := Fin 1) leftSingle).2 = _
    rw [coord_sumLinearIsometryEquiv_inr]
    simp [leftSingle]

example :
    coord (0 : Fin 1) (sumUnitary (B := ℂ) (ι := Fin 1) (κ := Fin 1) rightSingle).1 = 0 ∧
    coord (0 : Fin 1) (sumUnitary (B := ℂ) (ι := Fin 1) (κ := Fin 1) rightSingle).2 = 2 := by
  constructor
  · change coord (0 : Fin 1)
      (sumLinearIsometryEquiv (B := ℂ) (ι := Fin 1) (κ := Fin 1) rightSingle).1 = _
    rw [coord_sumLinearIsometryEquiv_inl]
    simp [rightSingle]
  · change coord (0 : Fin 1)
      (sumLinearIsometryEquiv (B := ℂ) (ι := Fin 1) (κ := Fin 1) rightSingle).2 = _
    rw [coord_sumLinearIsometryEquiv_inr]
    simp [rightSingle]

private def countableVector : Standard ℂ (ℕ ⊕ ℕ) :=
  single (B := ℂ) (Sum.inl (0 : ℕ)) Complex.I + single (B := ℂ) (Sum.inr (0 : ℕ)) 2

private theorem natInverse_zero : Equiv.natSumNatEquivNat.symm 0 = Sum.inl 0 := by
  apply Equiv.natSumNatEquivNat.injective
  simp [Equiv.natSumNatEquivNat_apply]

private theorem natInverse_one : Equiv.natSumNatEquivNat.symm 1 = Sum.inr 0 := by
  apply Equiv.natSumNatEquivNat.injective
  simp [Equiv.natSumNatEquivNat_apply]

example :
    coord (0 : ℕ)
      (doubleHUnitary (B := ℂ)
        (sumUnitary (B := ℂ) (ι := ℕ) (κ := ℕ) countableVector)) = Complex.I ∧
    coord (1 : ℕ)
      (doubleHUnitary (B := ℂ)
        (sumUnitary (B := ℂ) (ι := ℕ) (κ := ℕ) countableVector)) = 2 := by
  constructor <;>
    simp only [doubleHUnitary, CStarModule.UnitaryEquiv.trans_apply,
      CStarModule.UnitaryEquiv.symm_apply_apply, coord_reindexUnitary]
  · rw [natInverse_zero]
    simp [countableVector,
      coord_single_ne (show Sum.inl (0 : ℕ) ≠ Sum.inr 0 by simp)]
  · rw [natInverse_one]
    simp [countableVector,
      coord_single_ne (show Sum.inr (0 : ℕ) ≠ Sum.inl 0 by simp)]

example : reindexUnitary (B := ℂ) (Equiv.refl (Fin 0)) (0 : Standard ℂ (Fin 0)) = 0 :=
  map_zero _

end MathlibExtTest.StandardEquivCoordinates
