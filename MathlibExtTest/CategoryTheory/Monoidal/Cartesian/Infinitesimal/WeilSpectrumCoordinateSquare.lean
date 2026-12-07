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

/-!
In the dual numbers over `ZMod 4`, both `2` and `ε` square to zero, but `2ε` is nonzero.
The two-generator quotient can distinguish this product from zero, including after restriction
of a varying coordinate to a different parameter.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite WeilSpectrum
open scoped CommRingObj RingObj DualNumber

namespace WeilSpectrumCoordinateSquareTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev K := ZMod 4
private abbrev R := DualNumber K
private abbrev Q := CoordinateSquareAlgebra K (Fin 2)
private abbrev P := MvPolynomial (Fin 2) K
private abbrev D := firstOrderInfinitesimals (C := Type) R
private abbrev power := ∏ᶜ fun _ : Fin 2 ↦ D

private def scalars : K →+* (𝟙_ (Type 0) ⟶ R) where
  toFun a := ↾fun _ ↦ algebraMap K R a
  map_zero' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (algebraMap K R)
  map_one' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (algebraMap K R)
  map_add' a b := ConcreteCategory.hom_ext _ _ fun _ ↦ map_add (algebraMap K R) a b
  map_mul' a b := ConcreteCategory.hom_ext _ _ fun _ ↦ map_mul (algebraMap K R) a b

private def vary : Bool ⟶ R := ↾fun b ↦ if b then 2 else 0
private def constantEps : Bool ⟶ R := ↾fun _ ↦ ε
private def swap : Bool ⟶ Bool := ↾Bool.not
private def values : Fin 2 → (Bool ⟶ R) := ![vary, constantEps]

private theorem vary_sq : vary * vary = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  cases b <;> apply TrivSqZeroExt.ext <;> decide

private theorem constantEps_sq : constantEps * constantEps = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  exact DualNumber.eps_mul_eps

private theorem values_sq (i : Fin 2) : values i * values i = 0 := by
  fin_cases i
  · exact vary_sq
  · exact constantEps_sq

private abbrev J : Ideal P := Ideal.span (Set.range fun i : Fin 2 ↦ (MvPolynomial.X i : P) ^ 2)
private abbrev residue := Ideal.Quotient.mkₐ K J

private def nativePoint : PointHom scalars Q Bool := by
  letI := PolynomialLocus.scalarAlgebra R scalars Bool
  refine Ideal.Quotient.liftₐ J (MvPolynomial.aeval values) (fun p hp ↦ ?_)
  have hker : J ≤ RingHom.ker (MvPolynomial.aeval values : P →ₐ[K] (Bool ⟶ R)).toRingHom := by
    apply Ideal.span_le.2
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    change MvPolynomial.aeval values ((MvPolynomial.X i : P) ^ 2) = 0
    rw [map_pow, MvPolynomial.aeval_X, pow_two]
    exact values_sq i
  exact RingHom.mem_ker.mp (hker hp)

private theorem nativePoint_residue (p : P) :
    letI := PolynomialLocus.scalarAlgebra R scalars Bool
    nativePoint (residue p) = MvPolynomial.aeval values p := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  rw [nativePoint, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

private theorem nativePoint_generator (i : Fin 2) :
    nativePoint (coordinateSquareGenerator K (Fin 2) i) = values i := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  exact (nativePoint_residue (MvPolynomial.X i)).trans (MvPolynomial.aeval_X values i)

private def nativePower : Bool ⟶ power :=
  Pi.lift fun i ↦ firstOrderInfinitesimals.lift (values i) (values_sq i)

private abbrev representation := coordinateSquareRepresentableBy (Fin 2) scalars
private abbrev pi (i : Fin 2) := Pi.π (fun _ : Fin 2 ↦ D) i
private abbrev coord := firstOrderInfinitesimals.ι (C := Type) R
private abbrev mixed : P := MvPolynomial.X 0 * MvPolynomial.X 1

example : (nativePoint (residue mixed) true).snd = 2 ∧
    (nativePoint (residue mixed) false).snd = 0 := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  simp only [nativePoint_residue, mixed, map_mul, MvPolynomial.aeval_X]
  decide

example : nativePoint (residue mixed) true ≠ 0 := by
  intro h
  have hs := congrArg TrivSqZeroExt.snd h
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  rw [nativePoint_residue, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hs
  exact (by decide : (2 : K) ≠ 0) hs

-- The actual inverse is computed with the native product and equalizer, not the comparison law.
private theorem inverse_native : representation.homEquiv.symm nativePoint = nativePower := by
  unfold representation coordinateSquareRepresentableBy
  change CategoryTheory.WeilSpectrum.pointPower (Fin 2) scalars nativePoint = nativePower
  unfold CategoryTheory.WeilSpectrum.pointPower nativePower
  apply Pi.hom_ext
  intro i
  apply firstOrderInfinitesimals.hom_ext
  rw [Pi.lift_comp_π, Pi.lift_comp_π, firstOrderInfinitesimals.lift_ι,
    firstOrderInfinitesimals.lift_ι, nativePoint_generator]

example : ((representation.homEquiv.symm nativePoint ≫ pi 0 ≫ coord) true).fst = 2 ∧
    ((representation.homEquiv.symm nativePoint ≫ pi 1 ≫ coord) true).snd = 1 := by
  rw [inverse_native, nativePower, Pi.lift_comp_π_assoc, Pi.lift_comp_π_assoc,
    firstOrderInfinitesimals.lift_ι, firstOrderInfinitesimals.lift_ι]
  exact ⟨rfl, rfl⟩

-- Compute the forward map on a representative using the actual quotient lift.
private theorem forward_residue (z : Bool ⟶ power) (p : P) :
    letI := PolynomialLocus.scalarAlgebra R scalars Bool
    (representation.homEquiv z : PointHom scalars Q Bool) (residue p) =
      MvPolynomial.aeval (fun i ↦ z ≫ pi i ≫ coord) p := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  unfold representation coordinateSquareRepresentableBy
  change CategoryTheory.WeilSpectrum.powerPoint (Fin 2) scalars z (residue p) = _
  rw [CategoryTheory.WeilSpectrum.powerPoint, CategoryTheory.WeilSpectrum.evalSquare,
    ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

private theorem forward_mixed (z : Bool ⟶ power) :
    (representation.homEquiv z : PointHom scalars Q Bool) (residue mixed) =
      (z ≫ pi 0 ≫ coord) * (z ≫ pi 1 ≫ coord) := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  rw [forward_residue z mixed]
  simp only [mixed, map_mul, MvPolynomial.aeval_X]

example :
    (representation.homEquiv nativePower (residue mixed) true = ((0, 2) : R)) ∧
    (representation.homEquiv nativePower (residue mixed) false = 0) := by
  rw [forward_mixed nativePower]
  simp only [nativePower, Pi.lift_comp_π_assoc, firstOrderInfinitesimals.lift_ι]
  constructor <;> apply TrivSqZeroExt.ext <;> decide

example :
    (representation.homEquiv (swap ≫ nativePower) (residue mixed) false = ((0, 2) : R)) ∧
    (representation.homEquiv (swap ≫ nativePower) (residue mixed) true = 0) := by
  rw [forward_mixed (swap ≫ nativePower)]
  simp only [nativePower, Category.assoc, Pi.lift_comp_π_assoc, firstOrderInfinitesimals.lift_ι]
  constructor <;> apply TrivSqZeroExt.ext <;> decide

example : (representation.homEquiv nativePower : PointHom scalars Q Bool) = nativePoint := by
  rw [← inverse_native, Equiv.apply_symm_apply]

example : (((presheaf scalars Q).map swap.op nativePoint : PointHom scalars Q Bool)
    (residue mixed) false).snd = 2 := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  rw [presheaf_map_apply, nativePoint_residue, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  decide

example : ((swap ≫ representation.homEquiv.symm nativePoint ≫ pi 0 ≫ coord) false).fst = 2 ∧
    ((swap ≫ representation.homEquiv.symm nativePoint ≫ pi 1 ≫ coord) false).snd = 1 := by
  rw [inverse_native, nativePower, Pi.lift_comp_π_assoc, Pi.lift_comp_π_assoc,
    firstOrderInfinitesimals.lift_ι, firstOrderInfinitesimals.lift_ι]
  exact ⟨rfl, rfl⟩

example : (representation.homEquiv (swap ≫ nativePower) : PointHom scalars Q Bool) =
    (presheaf scalars Q).map swap.op nativePoint := by
  rw [← inverse_native, representation.homEquiv_comp, representation.homEquiv.apply_symm_apply]

example : basepoint representation (coordinateSquareAugmentation K (Fin 2)) =
    Pi.lift (fun _ : Fin 2 ↦ firstOrderInfinitesimals.zero (C := Type) R) :=
  coordinateSquare_basepoint (Fin 2) scalars

end WeilSpectrumCoordinateSquareTest
