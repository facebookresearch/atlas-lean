/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumFieldNonfaithfulness
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
The identity and the map killing epsilon give different disk maps when the
ambient ring is the rational dual numbers. A nonconstant square-zero point
distinguishes their epsilon readings, while the coefficient scalar is unchanged.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj

namespace WeilSpectrumFieldNonfaithfulnessTest

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Disk := firstOrderInfinitesimals (C := Type) W
private abbrev diskCoord := firstOrderInfinitesimals.ι (C := Type) W

private def dualScalars : ℚ →+* (𝟙_ (Type 0) ⟶ W) where
  toFun a := ↾fun _ ↦ algebraMap ℚ W a
  map_zero' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (algebraMap ℚ W)
  map_one' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (algebraMap ℚ W)
  map_add' a b := ConcreteCategory.hom_ext _ _ fun _ ↦ map_add (algebraMap ℚ W) a b
  map_mul' a b := ConcreteCategory.hom_ext _ _ fun _ ↦ map_mul (algebraMap ℚ W) a b

private abbrev dualRep := dualNumberRepresentableBy dualScalars
private abbrev keepOnDual : Disk ⟶ Disk := WeilSpectrum.map dualRep dualRep keep
private abbrev killOnDual : Disk ⟶ Disk := WeilSpectrum.map dualRep dualRep kill

private def value : Bool ⟶ W := ↾fun b ↦ TrivSqZeroExt.inr (if b then 7 else -4 : ℚ)

private theorem value_sq : value * value = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  change TrivSqZeroExt.inr (if b then 7 else -4 : ℚ) * TrivSqZeroExt.inr _ = (0 : W)
  exact TrivSqZeroExt.inr_mul_inr ℚ _ _

private def point : Bool ⟶ Disk := firstOrderInfinitesimals.lift value value_sq

private theorem original_coord : point ≫ diskCoord = value :=
  firstOrderInfinitesimals.lift_ι _ _

private theorem mapped_value (f : W →ₐ[ℚ] W) (a : W) :
    (dualRep.homEquiv (point ≫ WeilSpectrum.map dualRep dualRep f) : PointHom dualScalars W Bool)
      a = (dualRep.homEquiv point : PointHom dualScalars W Bool) (f a) := by
  let := PolynomialLocus.scalarAlgebra W dualScalars Bool
  rw [homEquiv_comp_map]
  rfl

private theorem keep_eps :
    (dualRep.homEquiv (point ≫ keepOnDual) : PointHom dualScalars W Bool) DualNumber.eps = value :=
  (mapped_value keep DualNumber.eps).trans
    ((dualNumber_homEquiv_eps dualScalars point).trans original_coord)

private theorem kill_eps :
    (dualRep.homEquiv (point ≫ killOnDual) : PointHom dualScalars W Bool) DualNumber.eps = 0 := by
  refine (mapped_value kill DualNumber.eps).trans ?_
  let := PolynomialLocus.scalarAlgebra W dualScalars Bool
  rw [show kill DualNumber.eps = 0 from kill_probe, map_zero]

private def epsilonRead (z : Bool ⟶ Disk) (b : Bool) : ℚ :=
  TrivSqZeroExt.snd (((dualRep.homEquiv z : PointHom dualScalars W Bool) DualNumber.eps) b)

example : (epsilonRead (point ≫ keepOnDual) false, epsilonRead (point ≫ keepOnDual) true) =
    (-4, 7) := by
  unfold epsilonRead
  rw [keep_eps]
  rfl

example : (epsilonRead (point ≫ killOnDual) false, epsilonRead (point ≫ killOnDual) true) =
    (0, 0) := by
  unfold epsilonRead
  rw [kill_eps]
  rfl

example : keepOnDual ≠ killOnDual := by
  intro h
  have hread := congrArg (fun f : Disk ⟶ Disk ↦ epsilonRead (point ≫ f) true) h
  unfold epsilonRead at hread
  rw [keep_eps, kill_eps] at hread
  exact (by decide : (7 : ℚ) ≠ 0) hread

private abbrev scalar := algebraMap ℚ W (-3)

private theorem mapped_scalar (f : W →ₐ[ℚ] W) :
    (dualRep.homEquiv (point ≫ WeilSpectrum.map dualRep dualRep f) : PointHom dualScalars W Bool)
      scalar = toUnit Bool ≫ dualScalars (-3) := by
  let := PolynomialLocus.scalarAlgebra W dualScalars Bool
  let p : PointHom dualScalars W Bool := dualRep.homEquiv point
  calc
    _ = p (f scalar) := mapped_value f scalar
    _ = p scalar := congrArg (fun w : W ↦ p w) (f.commutes (-3))
    _ = _ := (p.commutes (-3)).trans
      (PolynomialLocus.scalarAlgebra_algebraMap W dualScalars Bool (-3))

private def scalarRead (z : Bool ⟶ Disk) (b : Bool) : ℚ × ℚ :=
  let w := ((dualRep.homEquiv z : PointHom dualScalars W Bool) scalar) b
  (w.fst, w.snd)

example (b : Bool) : scalarRead (point ≫ keepOnDual) b = (-3, 0) ∧
    scalarRead (point ≫ killOnDual) b = (-3, 0) := by
  unfold scalarRead
  rw [mapped_scalar keep, mapped_scalar kill]
  exact ⟨rfl, rfl⟩

end WeilSpectrumFieldNonfaithfulnessTest
