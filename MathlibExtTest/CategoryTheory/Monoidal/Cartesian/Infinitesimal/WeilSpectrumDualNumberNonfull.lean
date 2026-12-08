/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum
import Mathlib.Algebra.Field.Rat

/-! Over the rational dual numbers, the original terminal representative maps to the
relative disk with nonzero epsilon coordinate. No rational algebra map from the dual
numbers to the scalars induces that arrow. -/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped RingObj CommRingObj

namespace WeilSpectrumDualNumberNonfullTests

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev W := DualNumber ℚ
private abbrev U := 𝟙_ (Type 0)
private abbrev D := firstOrderInfinitesimals (C := Type) W
private abbrev diskCoord := firstOrderInfinitesimals.ι (C := Type) W

private def scalars : ℚ →+* (U ⟶ W) where
  toFun r := ↾fun _ ↦ algebraMap ℚ W r
  map_zero' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (algebraMap ℚ W)
  map_one' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (algebraMap ℚ W)
  map_add' r s := ConcreteCategory.hom_ext _ _ fun _ ↦ map_add (algebraMap ℚ W) r s
  map_mul' r s := ConcreteCategory.hom_ext _ _ fun _ ↦ map_mul (algebraMap ℚ W) r s

private abbrev baseRep := unitRepresentableBy scalars
private abbrev dualRep := dualNumberRepresentableBy scalars
private abbrev induced (f : W →ₐ[ℚ] ℚ) : U ⟶ D := WeilSpectrum.map baseRep dualRep f

private def epsValue : U ⟶ W := ↾fun _ ↦ DualNumber.eps

private theorem eps_square : epsValue * epsValue = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  exact DualNumber.eps_mul_eps

private def supplied : U ⟶ D := firstOrderInfinitesimals.lift epsValue eps_square

private theorem supplied_coord : supplied ≫ diskCoord = epsValue :=
  firstOrderInfinitesimals.lift_ι _ _

private theorem eps_image (f : W →ₐ[ℚ] ℚ) : f DualNumber.eps = 0 := by
  have sq : f DualNumber.eps * f DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  exact (mul_eq_zero.mp sq).elim id id

private theorem induced_coord (f : W →ₐ[ℚ] ℚ) : induced f ≫ diskCoord = 0 := by
  let := PolynomialLocus.scalarAlgebra W scalars U
  change dualRep.homEquiv.symm ((baseRep.homEquiv (𝟙 U)).comp f) ≫ diskCoord = _
  rw [dualNumber_homEquiv_symm_ι]
  change (baseRep.homEquiv (𝟙 U) : PointHom scalars ℚ U) (f DualNumber.eps) = _
  rw [eps_image, map_zero]

example (f : W →ₐ[ℚ] ℚ) : induced f = firstOrderInfinitesimals.zero W := by
  apply firstOrderInfinitesimals.hom_ext
  exact (induced_coord f).trans (firstOrderInfinitesimals.zero_ι W).symm

private def terminalRead (p : U ⟶ D) : ℚ :=
  TrivSqZeroExt.snd ((p ≫ diskCoord) PUnit.unit)

private def restrictedRead (p : U ⟶ D) (b : Bool) : ℚ :=
  TrivSqZeroExt.snd (((presheaf scalars W).map (toUnit Bool).op (dualRep.homEquiv p) :
    PointHom scalars W Bool) DualNumber.eps b)

private theorem restricted_read (p : U ⟶ D) (b : Bool) :
    restrictedRead p b = terminalRead p := by
  unfold restrictedRead terminalRead
  rw [presheaf_map_apply, dualNumber_homEquiv_eps]
  rfl

private theorem terminal_supplied : terminalRead supplied = 1 := by
  unfold terminalRead
  rw [supplied_coord]
  rfl

private theorem terminal_induced (f : W →ₐ[ℚ] ℚ) : terminalRead (induced f) = 0 := by
  unfold terminalRead
  rw [induced_coord]
  rfl

example : terminalRead supplied = 1 ∧ restrictedRead supplied false = 1 ∧
    restrictedRead supplied true = 1 :=
  ⟨terminal_supplied, (restricted_read _ _).trans terminal_supplied,
    (restricted_read _ _).trans terminal_supplied⟩

example (f : W →ₐ[ℚ] ℚ) : terminalRead (induced f) = 0 ∧
    restrictedRead (induced f) false = 0 ∧ restrictedRead (induced f) true = 0 :=
  ⟨terminal_induced f, (restricted_read _ _).trans (terminal_induced f),
    (restricted_read _ _).trans (terminal_induced f)⟩

example : ¬ ∃ f : W →ₐ[ℚ] ℚ, WeilSpectrum.map baseRep dualRep f = supplied := by
  rintro ⟨f, hf⟩
  have h := congrArg terminalRead hf
  exact zero_ne_one ((terminal_induced f).symm.trans (h.trans terminal_supplied))

end WeilSpectrumDualNumberNonfullTests
