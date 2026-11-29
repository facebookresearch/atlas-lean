/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CanonicalStableMatrixModule
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.MatrixCyclicWorkingHeight
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.MatrixCyclicStabilizationNaturality
public import Mathlib.Data.Matrix.Basis
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# Nonzero commutators in finite and stable matrix CE diagrams

The matrix units E01 and E10 have commutator E00-E11, whose 00-entry is 1. The actual inclusion
into the stable nonunital matrix algebra preserves that bracket, which remains nonzero by
finite-stage injectivity. Size 2→3 extension retains the same entry and extends every wedge
factor. The actual stable CE chain map commutes with the boundary of the same wedge.
Coefficient extension Q→Q×Q sends the off-diagonal unit to entry (1,1), with no projectivity,
flatness or desired comparison outcome assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits ChevalleyEilenberg
open scoped TensorProduct

namespace MathlibExtTest.StableMatrixBracket

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev M := Matrix (Fin 2) (Fin 2) ℚ
private abbrev X : M := Matrix.single 0 1 1
private abbrev Y : M := Matrix.single 1 0 1
private abbrev Z : M := Matrix.single 0 0 1 - Matrix.single 1 1 1
private def include2 := canonicalStableMatrixLieInclusion ℚ ℚ 2
private theorem bracket_value : ⁅X, Y⁆ = Z := by
  rw [LieRing.of_associative_ring_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
private theorem Z_value : Z 0 0 = 1 := by norm_num [Z, Matrix.single_apply]
private theorem stable_bracket : ⁅include2 X, include2 Y⁆ = include2 Z :=
  (include2.map_lie X Y).symm.trans (congrArg include2 bracket_value)

example : ⁅X, Y⁆ 0 0 = 1 := by rw [bracket_value]; exact Z_value
example : Matrix.Stable.entries ℚ ℚ ⁅include2 X, include2 Y⁆ 0 0 = 1 := by
  rw [stable_bracket]
  exact (Matrix.Stable.entries_ofFinite_fin ℚ ℚ 2 Z (0 : Fin 2) (0 : Fin 2)).trans Z_value
example : ⁅include2 X, include2 Y⁆ ≠ 0 := by
  intro h
  have hz : include2 Z = include2 0 := stable_bracket.symm.trans (h.trans include2.map_zero.symm)
  have hZ : Z = 0 := Matrix.Stable.ofFinite_injective ℚ ℚ 2 hz
  have hv := congrArg (fun m : M => m 0 0) hZ
  rw [Z_value] at hv
  norm_num at hv

private def growth := Matrix.zeroExtendLieHom ℚ ℚ (show 2 ≤ 3 by decide)
example : growth ⁅X, Y⁆ 0 0 = 1 := by
  rw [bracket_value]
  change Matrix.zeroExtendLieHom ℚ ℚ (show 2 ≤ 3 by decide) Z (0 : Fin 3) (0 : Fin 3) = 1
  rw [Matrix.zeroExtendLieHom_apply_entry]
  norm_num [Z, Matrix.single_apply]
example : canonicalStableMatrixLieInclusion ℚ ℚ 3 (growth X) = include2 X :=
  congrArg (fun f => f X) (canonicalStableMatrixLieInclusion_zeroCorner ℚ ℚ
    (show 2 ≤ 3 by decide))

private abbrev wedge := exteriorPower.ιMulti ℚ 2 ![X, Y]
example : ((matrixPositiveTailMap ℚ ℚ (show 2 ≤ 3 by decide)).f 1).hom wedge =
    exteriorPower.ιMulti ℚ 2 ![growth X, growth Y] := by
  have h := matrixPositiveTailMap_pure ℚ ℚ (show 2 ≤ 3 by decide) 1 ![X, Y]
  exact h.trans (by
    apply congrArg (exteriorPower.ιMulti ℚ 2)
    funext i
    fin_cases i <;> rfl)

private def ceInclude := canonicalStableMatrixCEInclusion ℚ ℚ 2
example : ((canonicalStableMatrixCEComplex ℚ ℚ).d 2 1).hom ((ceInclude.f 2).hom wedge) =
    (ceInclude.f 1).hom (((matrixComplex ℚ ℚ 2).d 2 1).hom wedge) := by
  have h := congrArg (fun f => f.hom wedge) (ceInclude.comm 2 1)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h
example : (matrixComplex ℚ ℚ 2).d 1 0 = 0 := matrixComplex_d_one_zero ℚ ℚ 2

private def coefficient : ℚ →ₐ[ℚ] ℚ × ℚ := Algebra.ofId ℚ (ℚ × ℚ)
example : Matrix.coefficientLieHom ℚ ℚ coefficient 2 X 0 1 = (1, 1) := by
  rw [Matrix.coefficientLieHom_apply_entry]
  norm_num [coefficient, X, Matrix.single_apply]
example : (Matrix.zeroExtendLieHom ℚ (ℚ × ℚ) (show 2 ≤ 3 by decide))
    (Matrix.coefficientLieHom ℚ ℚ coefficient 2 X) =
      Matrix.coefficientLieHom ℚ ℚ coefficient 3 (growth X) := by
  exact (Matrix.coefficientLieHom_zeroExtend ℚ ℚ coefficient (show 2 ≤ 3 by decide) X).symm

end MathlibExtTest.StableMatrixBracket
