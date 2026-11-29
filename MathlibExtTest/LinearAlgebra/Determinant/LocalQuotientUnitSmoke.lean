/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Determinant.QuotientBaseChange
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A residue-detected determinant unit distinct from one

Over the local field ℤ/5, the swap on two coordinates induces a bijection on
the quotient by the maximal ideal. Its determinant unit has value −1≠1.
Both the underlying-value and residue formulas are applied to that unit.
-/

@[expose] public section
noncomputable section
namespace MathlibExtTest.LocalQuotientUnit

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

abbrev R := ZMod 5
abbrev S := Fin 2 → R

def swap : S →ₗ[R] S := Matrix.toLin' !![0, 1; 1, 0]

private theorem swap_swap (x : S) : swap (swap x) = x := by
  ext i
  fin_cases i <;> simp [swap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem residue_bijective : Function.Bijective
    (swap.quotientBaseChange (IsLocalRing.maximalIdeal R)) := by
  have hinv : Function.Involutive
      (swap.quotientBaseChange (IsLocalRing.maximalIdeal R)) := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.quotientBaseChange_mk, LinearMap.quotientBaseChange_mk, swap_swap]
  exact hinv.bijective

example : IsUnit swap.det :=
  LinearMap.isUnit_det_of_bijective_quotientBaseChange swap residue_bijective

example :
    (LinearMap.detUnitOfBijectiveQuotientBaseChange swap residue_bijective : R) = -1 ∧
      (LinearMap.detUnitOfBijectiveQuotientBaseChange swap residue_bijective : R) ≠ 1 := by
  have hd : swap.det = (-1 : R) := by norm_num [swap, Matrix.det_fin_two]
  constructor
  · rw [LinearMap.coe_detUnitOfBijectiveQuotientBaseChange, hd]
  · rw [LinearMap.coe_detUnitOfBijectiveQuotientBaseChange, hd]
    norm_num

example :
    Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).toMonoidHom
      (LinearMap.detUnitOfBijectiveQuotientBaseChange swap residue_bijective) =
        LinearEquiv.det (LinearEquiv.ofBijective
          (swap.quotientBaseChange (IsLocalRing.maximalIdeal R)) residue_bijective) :=
  LinearMap.residue_detUnitOfBijectiveQuotientBaseChange swap residue_bijective

end MathlibExtTest.LocalQuotientUnit
