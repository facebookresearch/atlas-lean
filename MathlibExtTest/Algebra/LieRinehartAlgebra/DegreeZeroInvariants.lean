/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.DegreeZeroInvariants
import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Anchor invariants for polynomial derivations fixing one coordinate. -/

open CategoryTheory LieRinehartCohomology MvPolynomial
open scoped LieRing

noncomputable section

private abbrev P := MvPolynomial (Fin 2) ℚ
private abbrev Der := Derivation ℚ P P
private abbrev Y : P := X 1

private def fixY : LieRinehartSubalgebra P Der where
  carrier := {D | D Y = 0}
  zero_mem' := rfl
  add_mem' := by
    intro D E hD hE
    change D Y + E Y = 0
    rw [hD, hE, add_zero]
  smul_mem' := by
    intro a D hD
    change a * D Y = 0
    rw [hD, mul_zero]
  lie_mem' := by
    intro D E hD hE
    change D (E Y) - E (D Y) = 0
    rw [hD, hE, map_zero, map_zero, sub_zero]

private def partialX : fixY := ⟨pderiv 0, pderiv_X_of_ne (by decide)⟩

-- The subalgebra acts nontrivially on X, which therefore does not represent an invariant.
example : ⁅partialX, (X 0 : P)⁆ = 1 := pderiv_X_self 0

example : (X 0 : P) ∉ anchorInvariants ℚ (A := P) (L := fixY) := by
  intro h
  have hz := (mem_anchorInvariants ℚ (L := fixY) (X 0 : P)).1 h partialX
  exact one_ne_zero ((pderiv_X_self (R := ℚ) 0).symm.trans hz)

private def invariantY : anchorInvariants ℚ (A := P) (L := fixY) :=
  ⟨Y, (mem_anchorInvariants ℚ (L := fixY) Y).2 fun D ↦ D.property⟩

private abbrev S := zeroDegreeShortComplex ℚ (A := P) (L := fixY)
private abbrev identify := h0InvariantsEquiv ℚ (A := P) (L := fixY)

-- The literal cycle inclusion and the class readback both recover the polynomial Y.
example : S.iCycles (invariantCycle ℚ invariantY) = Y ∧
    (identify (S.homologyπ (invariantCycle ℚ invariantY))).val = Y := by
  refine ⟨iCycles_invariantCycle ℚ invariantY, ?_⟩
  change (identify (h0Class ℚ invariantY)).val = Y
  rw [h0InvariantsEquiv_h0Class]
  rfl

-- The inverse uses the actual homology projection, and the polynomial class differs from one.
example : identify.symm invariantY = S.homologyπ (invariantCycle ℚ invariantY) ∧
    h0Class ℚ invariantY ≠ h0Class ℚ (1 : anchorInvariants ℚ (A := P) (L := fixY)) := by
  refine ⟨h0InvariantsEquiv_symm_apply ℚ invariantY, ?_⟩
  intro h
  have hinv := congrArg (h0InvariantsEquiv ℚ (A := P) (L := fixY)) h
  rw [h0InvariantsEquiv_h0Class, h0InvariantsEquiv_h0Class] at hinv
  have hv := congrArg (fun a : anchorInvariants ℚ (A := P) (L := fixY) ↦ a.val) hinv
  change Y = 1 at hv
  have he := congrArg (eval (fun _ : Fin 2 ↦ (0 : ℚ))) hv
  norm_num at he
