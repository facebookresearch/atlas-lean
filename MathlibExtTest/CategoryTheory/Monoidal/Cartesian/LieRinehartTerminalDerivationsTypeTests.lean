/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartTerminalDerivationsType
import Mathlib.Algebra.Polynomial.Derivation

/-! The anchor of the internal derivations of `ℚ[X]` lands in ordinary polynomial derivations. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory ModuleObjCat
open CategoryTheory.LieRinehartObjCat CategoryTheory.LieRinehartObjCat.TypeDerivations
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

noncomputable section

namespace LieRinehartTerminalDerivationsTypeTest

attribute [local instance] commRingObj ModuleObj.regular

open Polynomial

private abbrev Poly := ℚ[X]
private abbrev Native := Derivation ℚ Poly Poly
private abbrev i := algebraArrow ℚ Poly
private abbrev Internal := ModuleObjCat.derivations i Poly

private abbrev source : LieRinehartObjCat i where
  carrier := { X := Internal, moduleObj := derivationsModuleObj (i := i) (X := Poly) }
  bracket := derivationsBracket i
  anchor := derivationsAnchor i
  laws := derivations_isLieRinehartAlgebra i

private def point {V : Type} (v : V) : PUnit ⟶ V := ↾fun _ ↦ v

private def family (d : Native) : PUnit ⟶ Internal :=
  classifyDerivation (↾fun p : Poly × PUnit ↦ d p.1)
    { map_add := fun a b _ ↦ ConcreteCategory.ext_apply fun t ↦ map_add d (a t) (b t)
      map_smul := fun r a _ ↦ ConcreteCategory.ext_apply fun t ↦ by
        change d ((algebraMap ℚ Poly (r t)) * (a t)) = (algebraMap ℚ Poly (r t)) * d (a t)
        have h : d (r t • (a t : Poly)) = r t • d (a t) := d.toLinearMap.map_smul (r t) (a t)
        rw [Algebra.smul_def, Algebra.smul_def] at h
        exact h }
    { map_mul := fun a b _ ↦ ConcreteCategory.ext_apply fun t ↦ d.leibniz (a t) (b t) }

private theorem family_value (d : Native) (a : Poly) :
    derivationValue (point a) (family d) PUnit.unit = d a := by
  rw [← Category.id_comp (family d), family, derivationValue_classifyDerivation]
  rfl

private def terminalArrow : source ⟶ derivationsObj ℚ Poly :=
  (derivationsIsTerminal (R := ℚ) (A := Poly)).from source

private def image (d : PUnit ⟶ Internal) : Native := terminalArrow.linear.hom (d PUnit.unit)

private theorem source_anchor_family (d : Native) (a : Poly) :
    source.anchor (family d PUnit.unit, a) = d a := by
  have he := congrArg (fun k : PUnit ⟶ Poly ↦ k PUnit.unit)
    (lift_derivationsAnchor (family d) (point a))
  change source.anchor (family d PUnit.unit, a) =
    derivationValue (point a) (family d) PUnit.unit at he
  exact he.trans (family_value d a)

private lemma image_family (d : Native) : image (family d) = d := by
  apply Derivation.ext
  intro a
  exact (anchorLift_apply source (family d PUnit.unit) a).trans (source_anchor_family d a)

private abbrev dx : Native := Polynomial.derivative'

example : source.anchor (family dx PUnit.unit, Polynomial.X) = (1 : Poly) := by
  rw [source_anchor_family, Polynomial.derivative'_apply, Polynomial.derivative_X]

example : image (family dx) Polynomial.X = (1 : Poly) := by
  rw [image_family, Polynomial.derivative'_apply, Polynomial.derivative_X]

example : source.anchor (family dx PUnit.unit, algebraMap ℚ Poly 7) = 0 :=
  (source_anchor_family dx (algebraMap ℚ Poly 7)).trans (dx.map_algebraMap 7)

example : image (family dx) (algebraMap ℚ Poly 7) = 0 :=
  (image (family dx)).map_algebraMap 7

private abbrev xdx : Native := (Polynomial.X : Poly) • dx

private theorem family_value_at (d : Native) (a : PUnit ⟶ Poly) :
    derivationValue a (family d) PUnit.unit = d (a PUnit.unit) := by
  have ha : a = point (a PUnit.unit) :=
    ConcreteCategory.ext_apply fun t ↦ by cases t; rfl
  exact (congrArg (fun f : PUnit ⟶ Poly ↦ derivationValue f (family d) PUnit.unit) ha).trans
    (family_value d (a PUnit.unit))

/-- The commutator of the two classified source derivations takes `X` to `1`. -/
example : derivationValue (point (Polynomial.X : Poly))
    (lift (family dx) (family xdx) ≫ source.bracket) PUnit.unit = (1 : Poly) := by
  let x := point (Polynomial.X : Poly)
  have h := congrArg (fun f : PUnit ⟶ Poly ↦ f PUnit.unit)
    (derivationValue_derivationsBracket (family dx) (family xdx) x)
  calc
    _ = dx (xdx Polynomial.X) - xdx (dx Polynomial.X) := by
      change derivationValue x (lift (family dx) (family xdx) ≫ derivationsBracket i)
          PUnit.unit = _
      rw [sub_eq_add_neg] at h
      change _ = derivationValue (derivationValue x (family xdx)) (family dx) PUnit.unit +
        -derivationValue (derivationValue x (family dx)) (family xdx) PUnit.unit at h
      simp only [family_value_at] at h
      have hx : x PUnit.unit = (Polynomial.X : Poly) := rfl
      rw [hx] at h
      simpa only [sub_eq_add_neg] using h
    _ = 1 := by
      have hx : dx Polynomial.X = (1 : Poly) := by
        rw [Polynomial.derivative'_apply, Polynomial.derivative_X]
      rw [smul_apply, smul_apply, hx, smul_eq_mul, Derivation.map_one_eq_zero, mul_one]
      simp [hx]

example : image (lift (family dx) (family xdx) ≫ source.bracket) Polynomial.X = (1 : Poly) := by
  have h := ConcreteCategory.congr_hom
    (Hom.map_bracket_apply terminalArrow (family dx) (family xdx)) PUnit.unit
  change image (lift (family dx) (family xdx) ≫ source.bracket) =
    ⁅image (family dx), image (family xdx)⁆ at h
  rw [h, image_family, image_family, Derivation.commutator_apply, smul_apply, smul_apply]
  have hx : dx Polynomial.X = (1 : Poly) := by
    rw [Polynomial.derivative'_apply, Polynomial.derivative_X]
  rw [hx, smul_eq_mul, Derivation.map_one_eq_zero, mul_one]
  simp [hx]

example (f : source ⟶ derivationsObj ℚ Poly) : f = terminalArrow :=
  (derivationsIsTerminal (R := ℚ) (A := Poly)).hom_ext _ _

#print axioms TypeDerivations.derivationsObj
#print axioms TypeDerivations.derivationsIsTerminal

end LieRinehartTerminalDerivationsTypeTest
