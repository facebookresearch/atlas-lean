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

section CyclicTransport

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev Coeff := ℚ × ℚ × ℚ

@[simp] private lemma bracket_zero (x y : Coeff) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]

local instance : LieRinehartRing Coeff Coeff where
  lie_smul_eq_mul' := by intros; simp only [bracket_zero, mul_zero]
  leibniz_mul_right' := by intros; simp only [bracket_zero, smul_zero, zero_mul, add_zero]
  leibniz_smul_right' := by intros; simp only [bracket_zero, smul_zero, zero_smul, add_zero]

local instance : LieRinehartAlgebra ℚ Coeff Coeff where
  smul_lie := by intros; simp only [bracket_zero, smul_zero]
  lie_smul := by intros; simp only [bracket_zero, smul_zero]

private def rotateCoefficients : Coeff ≃ₐ[ℚ] Coeff where
  toFun a := (a.2.2, a.1, a.2.1)
  invFun a := (a.2.1, a.2.2, a.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def rotateLie : LieRinehartAlgebra.Equiv rotateCoefficients Coeff Coeff where
  toLieEquiv :=
    { rotateCoefficients.toLinearEquiv with
      map_lie' := by
        intros
        simp only [bracket_zero]
        rfl }
  map_coeff_smul' a x := by
    change rotateCoefficients (a * x) = rotateCoefficients a * rotateCoefficients x
    exact map_mul _ _ _
  map_anchor' := by intros; simp only [bracket_zero, map_zero]

private abbrev Invariants := anchorInvariants ℚ (A := Coeff) (L := Coeff)

private def invariant (a : Coeff) : Invariants :=
  ⟨a, (mem_anchorInvariants ℚ (L := Coeff) a).2 (fun x ↦ bracket_zero x a)⟩

private abbrev first : Invariants := invariant (1, 0, 0)
private abbrev second : Invariants := invariant (0, 1, 0)
private abbrev third : Invariants := invariant (0, 0, 1)
private abbrev zeroComplex := zeroDegreeShortComplex ℚ (A := Coeff) (L := Coeff)
private abbrev readInvariant := h0InvariantsEquiv ℚ (A := Coeff) (L := Coeff)

private def classOf (a : Invariants) : lowDegreeH0 ℚ (A := Coeff) (L := Coeff) :=
  zeroComplex.homologyπ (invariantCycle ℚ a)

private lemma classOf_injective : Function.Injective classOf := by
  intro a b h
  have he := congrArg readInvariant h
  change readInvariant (h0Class ℚ a) = readInvariant (h0Class ℚ b) at he
  rw [h0InvariantsEquiv_h0Class, h0InvariantsEquiv_h0Class] at he
  exact he

-- The forward image is distinct from both the original and the inverse image.
example : classOf first ≠ classOf second ∧ classOf second ≠ classOf third := by
  constructor
  · intro h
    have he := congrArg (fun a : Invariants ↦ a.val.1) (classOf_injective h)
    change (1 : ℚ) = 0 at he
    exact one_ne_zero he
  · intro h
    have he := congrArg (fun a : Invariants ↦ a.val.2.1) (classOf_injective h)
    change (1 : ℚ) = 0 at he
    exact one_ne_zero he

private abbrev transport := ShortComplex.homologyMap rotateLie.h0TransportShortComplex

private lemma transport_class (a : Invariants) :
    transport (classOf a) = classOf (rotateLie.anchorInvariantsEquiv a) :=
  rotateLie.homologyMap_h0Class a

example : transport (classOf first) = classOf second ∧
    transport (classOf second) = classOf third := by
  constructor
  · rw [transport_class]
    apply congrArg classOf
    apply Subtype.ext
    rw [rotateLie.anchorInvariantsEquiv_val]
    rfl
  · rw [transport_class]
    apply congrArg classOf
    apply Subtype.ext
    rw [rotateLie.anchorInvariantsEquiv_val]
    rfl

example : (readInvariant (transport (classOf first))).val = ((0, 1, 0) : Coeff) := by
  rw [rotateLie.h0InvariantsEquiv_homologyMap]
  change (rotateLie.anchorInvariantsEquiv (readInvariant (h0Class ℚ first))).val = _
  rw [h0InvariantsEquiv_h0Class, rotateLie.anchorInvariantsEquiv_val]
  rfl

end CyclicTransport
