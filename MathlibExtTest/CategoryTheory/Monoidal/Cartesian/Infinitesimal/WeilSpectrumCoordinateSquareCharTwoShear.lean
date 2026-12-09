/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumCoordinateSquare
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.Ring

/-!
In characteristic two, replacing the first square-zero generator by the sum of
both generators gives an endomorphism of the coordinatewise quotient. Its
represented spectrum map changes the first coordinate, retains the second,
and preserves the nonzero mixed reading on the supplied point.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory WeilSpectrum
open scoped CommRingObj RingObj

namespace WeilSpectrumCoordinateSquareCharTwoShearTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev K := ZMod 2
private abbrev Q := CoordinateSquareAlgebra K (Fin 2)
private abbrev gen := coordinateSquareGenerator K (Fin 2)

private theorem two_zero : (2 : Q) = 0 := by
  calc
    (2 : Q) = algebraMap K Q (2 : K) := (map_ofNat (algebraMap K Q) 2).symm
    _ = 0 := by rw [show (2 : K) = 0 from rfl, map_zero]

private theorem sum_sq : (gen 0 + gen 1) ^ 2 = 0 := by
  calc
    _ = gen 0 ^ 2 + gen 1 ^ 2 + 2 * (gen 0 * gen 1) := by ring
    _ = 0 := by
      rw [show gen 0 ^ 2 = 0 from generator_sq K (Fin 2) 0,
        show gen 1 ^ 2 = 0 from generator_sq K (Fin 2) 1, two_zero, zero_mul, zero_add, zero_add]

private def shearValues (i : Fin 2) : Q := if i = 0 then gen 0 + gen 1 else gen 1

private theorem shearValues_sq (i : Fin 2) : shearValues i * shearValues i = 0 := by
  by_cases h : i = 0
  · rw [shearValues, ite_eq_left h, ← pow_two, sum_sq]
  · rw [shearValues, ite_eq_right h, ← pow_two, generator_sq]

private def shear : Q →ₐ[K] Q := evalSquare shearValues shearValues_sq

private theorem shear_left : shear (gen 0) = gen 0 + gen 1 :=
  (evalSquare_generator shearValues shearValues_sq 0).trans (ite_eq_left rfl)

private theorem shear_right : shear (gen 1) = gen 1 :=
  (evalSquare_generator shearValues shearValues_sq 1).trans (ite_eq_right (by decide))

private abbrev Inner := DualNumber K
private abbrev R := DualNumber Inner
private abbrev Stage := 𝟙_ (Type 0)
private abbrev Disk := firstOrderInfinitesimals (C := Type) R
private abbrev Power := ∏ᶜ fun _ : Fin 2 ↦ Disk
private abbrev pi (i : Fin 2) := Pi.π (fun _ : Fin 2 ↦ Disk) i
private abbrev coord := firstOrderInfinitesimals.ι (C := Type) R

private def scalars : K →+* (Stage ⟶ R) where
  toFun a := ↾fun _ ↦ algebraMap K R a
  map_zero' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (algebraMap K R)
  map_one' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (algebraMap K R)
  map_add' a b := ConcreteCategory.hom_ext _ _ fun _ ↦ map_add (algebraMap K R) a b
  map_mul' a b := ConcreteCategory.hom_ext _ _ fun _ ↦ map_mul (algebraMap K R) a b

private abbrev rep := coordinateSquareRepresentableBy (Fin 2) scalars
private abbrev shearMap : Power ⟶ Power := WeilSpectrum.map rep rep shear

private def leftAxis : R := TrivSqZeroExt.inl (DualNumber.eps : Inner)
private def rightAxis : R := TrivSqZeroExt.inr (1 : Inner)

private theorem left_sq : leftAxis * leftAxis = 0 := by
  have h : (DualNumber.eps : Inner) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  calc
    _ = (TrivSqZeroExt.inl ((DualNumber.eps : Inner) * DualNumber.eps) : R) :=
      TrivSqZeroExt.inl_mul_inl Inner _ _
    _ = _ := by rw [h, TrivSqZeroExt.inl_zero]

private theorem right_sq : rightAxis * rightAxis = 0 := TrivSqZeroExt.inr_mul_inr Inner _ _

private def data (i : Fin 2) : R := if i = 0 then leftAxis else rightAxis
private def axis (i : Fin 2) : Stage ⟶ R := ↾fun _ ↦ data i

private theorem axis_sq (i : Fin 2) : axis i * axis i = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  change data i * data i = 0
  by_cases h : i = 0
  · simpa only [data, ite_eq_left h] using left_sq
  · simpa only [data, ite_eq_right h] using right_sq

private def input : Stage ⟶ Power :=
  Pi.lift fun i ↦ firstOrderInfinitesimals.lift (axis i) (axis_sq i)

private theorem input_coord (i : Fin 2) : input ≫ pi i ≫ coord = axis i := by
  rw [input, Pi.lift_comp_π_assoc, firstOrderInfinitesimals.lift_ι]

private theorem input_generator (i : Fin 2) :
    (rep.homEquiv input : PointHom scalars Q Stage) (gen i) = axis i :=
  (coordinateSquare_homEquiv_generator (Fin 2) scalars input i).trans (input_coord i)

private abbrev moved : Stage ⟶ Power := input ≫ shearMap

private theorem map_generator (a : Q) :
    (rep.homEquiv moved : PointHom scalars Q Stage) a =
      (rep.homEquiv input : PointHom scalars Q Stage) (shear a) := by
  let := PolynomialLocus.scalarAlgebra R scalars Stage
  change (rep.homEquiv (input ≫ shearMap) : PointHom scalars Q Stage) a = _
  rw [homEquiv_comp_map]
  rfl

private theorem moved_left : (rep.homEquiv moved : PointHom scalars Q Stage) (gen 0) =
    axis 0 + axis 1 := by
  let := PolynomialLocus.scalarAlgebra R scalars Stage
  rw [map_generator, shear_left, map_add, input_generator, input_generator]

private theorem moved_right : (rep.homEquiv moved : PointHom scalars Q Stage) (gen 1) = axis 1 := by
  rw [map_generator, shear_right, input_generator]

private def readAxis (z : Stage ⟶ Power) (i : Fin 2) : R := (z ≫ pi i ≫ coord) PUnit.unit

private theorem input_axis (i : Fin 2) : readAxis input i = data i :=
  ConcreteCategory.congr_hom (input_coord i) PUnit.unit

example : (readAxis input 0, readAxis input 1) = (leftAxis, rightAxis) :=
  Prod.ext (input_axis 0) (input_axis 1)

example : readAxis input 0 ≠ 0 ∧ readAxis input 1 ≠ 0 ∧ readAxis input 0 ≠ readAxis input 1 := by
  rw [input_axis, input_axis]
  exact ⟨fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (congrArg (fun a : R ↦ a.fst.snd) h),
    fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (congrArg (fun a : R ↦ a.snd.fst) h),
    fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (congrArg (fun a : R ↦ a.fst.snd) h)⟩

private theorem moved_axes : (readAxis moved 0, readAxis moved 1) =
    (leftAxis + rightAxis, rightAxis) := by
  refine Prod.ext ?_ ?_
  · exact ConcreteCategory.congr_hom
      ((coordinateSquare_homEquiv_generator (Fin 2) scalars moved 0).symm.trans moved_left)
      PUnit.unit
  · exact ConcreteCategory.congr_hom
      ((coordinateSquare_homEquiv_generator (Fin 2) scalars moved 1).symm.trans moved_right)
      PUnit.unit

example : ((readAxis moved 0).fst.snd, (readAxis moved 0).snd.fst,
    (readAxis moved 1).fst.snd, (readAxis moved 1).snd.fst) = (1, 1, 0, 1) :=
  (congrArg (fun p : R × R ↦ (p.1.fst.snd, p.1.snd.fst, p.2.fst.snd, p.2.snd.fst))
    moved_axes).trans rfl

private def mixedCoefficient (z : R) : K := z.snd.snd

private theorem mixed_value : mixedCoefficient (leftAxis * rightAxis) = 1 := by
  rw [leftAxis, rightAxis, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  rfl

private def readMixed (z : Stage ⟶ Power) : K :=
  mixedCoefficient (((rep.homEquiv z : PointHom scalars Q Stage) (gen 0 * gen 1)) PUnit.unit)

example : readMixed input = 1 := by
  let := PolynomialLocus.scalarAlgebra R scalars Stage
  unfold readMixed
  rw [map_mul, input_generator, input_generator]
  exact mixed_value

example : readMixed moved = 1 := by
  let := PolynomialLocus.scalarAlgebra R scalars Stage
  unfold readMixed
  rw [map_mul, moved_left, moved_right]
  change mixedCoefficient ((leftAxis + rightAxis) * rightAxis) = 1
  rw [add_mul, right_sq, add_zero]
  exact mixed_value

end WeilSpectrumCoordinateSquareCharTwoShearTest
