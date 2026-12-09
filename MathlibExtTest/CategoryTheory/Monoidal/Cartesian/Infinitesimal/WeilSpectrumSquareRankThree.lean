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
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
The three square-zero coordinates of the iterated rational dual numbers have
nonzero triple product. The coordinate-square representation detects this cubic,
and its inverse reads a separately supplied permutation with different coefficients.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory WeilSpectrum
open scoped CommRingObj RingObj

namespace MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumSquareRankThree

private abbrev Inner := DualNumber ℚ
private abbrev Middle := DualNumber Inner
private abbrev R := DualNumber Middle

private local instance : CommRing Inner := inferInstanceAs (CommRing (TrivSqZeroExt ℚ ℚ))
private local instance : CommRing Middle := inferInstanceAs (CommRing (TrivSqZeroExt Inner Inner))
private local instance : CommRing R := inferInstanceAs (CommRing (TrivSqZeroExt Middle Middle))
private local instance : CommRingObj (C := Type) R := PointwiseRingTest.typeCommRingObj R

private abbrev Q := CoordinateSquareAlgebra ℚ (Fin 3)
private abbrev P := MvPolynomial (Fin 3) ℚ
private abbrev D := firstOrderInfinitesimals (C := Type) R
private abbrev Power := ∏ᶜ fun _ : Fin 3 ↦ D
private abbrev Stage := 𝟙_ (Type 0)

private def axis0 (a : ℚ) : R :=
  TrivSqZeroExt.inl (TrivSqZeroExt.inl (TrivSqZeroExt.inr a : Inner) : Middle)
private def axis1 (a : ℚ) : R :=
  TrivSqZeroExt.inl (TrivSqZeroExt.inr (TrivSqZeroExt.inl a : Inner) : Middle)
private def axis2 (a : ℚ) : R :=
  TrivSqZeroExt.inr (TrivSqZeroExt.inl (TrivSqZeroExt.inl a : Inner) : Middle)

private theorem inl_sq {S : Type} [CommRing S] (a : S) (h : a * a = 0) :
    (TrivSqZeroExt.inl a : DualNumber S) * TrivSqZeroExt.inl a = 0 :=
  (TrivSqZeroExt.inl_mul_inl (M := S) a a).trans
    ((congrArg (TrivSqZeroExt.inl : S → DualNumber S) h).trans (TrivSqZeroExt.inl_zero S))

private theorem axis0_sq (a : ℚ) : axis0 a * axis0 a = 0 :=
  inl_sq (S := Middle) _ (inl_sq (S := Inner) _ (TrivSqZeroExt.inr_mul_inr ℚ a a))
private theorem axis1_sq (a : ℚ) : axis1 a * axis1 a = 0 :=
  inl_sq (S := Middle) _ (TrivSqZeroExt.inr_mul_inr Inner _ _)
private theorem axis2_sq (a : ℚ) : axis2 a * axis2 a = 0 :=
  TrivSqZeroExt.inr_mul_inr Middle _ _

private def scalars : ℚ →+* (Stage ⟶ R) where
  toFun a := ↾fun _ ↦ algebraMap ℚ R a
  map_zero' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (algebraMap ℚ R)
  map_one' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (algebraMap ℚ R)
  map_add' a b := by
    apply ConcreteCategory.hom_ext
    intro _
    change algebraMap ℚ R (a + b) = algebraMap ℚ R a + algebraMap ℚ R b
    exact map_add (algebraMap ℚ R) a b
  map_mul' a b := ConcreteCategory.hom_ext _ _ fun _ ↦ map_mul (algebraMap ℚ R) a b

private def forwardAxes : Fin 3 → R := ![axis0 2, axis1 3, axis2 5]
private def backwardAxes : Fin 3 → R := ![axis2 7, axis0 (-11), axis1 13]
private def forwardEntry (i : Fin 3) : Stage ⟶ R := ↾fun _ ↦ forwardAxes i
private def backwardEntry (i : Fin 3) : Stage ⟶ R := ↾fun _ ↦ backwardAxes i

private theorem forwardSq (i : Fin 3) : forwardEntry i * forwardEntry i = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  fin_cases i
  · change axis0 2 * axis0 2 = (0 : R)
    exact axis0_sq 2
  · change axis1 3 * axis1 3 = (0 : R)
    exact axis1_sq 3
  · change axis2 5 * axis2 5 = (0 : R)
    exact axis2_sq 5

private theorem backwardSq (i : Fin 3) : backwardEntry i * backwardEntry i = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  fin_cases i
  · change axis2 7 * axis2 7 = (0 : R)
    exact axis2_sq 7
  · change axis0 (-11) * axis0 (-11) = (0 : R)
    exact axis0_sq (-11)
  · change axis1 13 * axis1 13 = (0 : R)
    exact axis1_sq 13

private abbrev rep := coordinateSquareRepresentableBy (Fin 3) scalars
private abbrev projection (i : Fin 3) := Pi.π (fun _ : Fin 3 ↦ D) i
private abbrev diskCoord := firstOrderInfinitesimals.ι (C := Type) R
private abbrev qgen (i : Fin 3) := coordinateSquareGenerator ℚ (Fin 3) i
private abbrev J : Ideal P := Ideal.span (Set.range fun i : Fin 3 ↦ (MvPolynomial.X i : P) ^ 2)
private abbrev residue := Ideal.Quotient.mkₐ ℚ J

private def lifted : Stage ⟶ Power :=
  Pi.lift fun i ↦ firstOrderInfinitesimals.lift (forwardEntry i) (forwardSq i)
private abbrev forwardPoint : PointHom scalars Q Stage := rep.homEquiv lifted

private theorem forward_generator (i : Fin 3) : forwardPoint (qgen i) = forwardEntry i := by
  rw [coordinateSquare_homEquiv_generator, lifted, Pi.lift_comp_π_assoc,
    firstOrderInfinitesimals.lift_ι]

private def backwardPolynomial : PointHom scalars P Stage :=
  letI := PolynomialLocus.scalarAlgebra R scalars Stage
  MvPolynomial.aeval backwardEntry

private theorem backwardKills (p : P) (hp : p ∈ J) : backwardPolynomial p = 0 := by
  let := PolynomialLocus.scalarAlgebra R scalars Stage
  have hker : J ≤ RingHom.ker backwardPolynomial.toRingHom := by
    apply Ideal.span_le.2
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    change MvPolynomial.aeval backwardEntry ((MvPolynomial.X i : P) ^ 2) = 0
    rw [map_pow, MvPolynomial.aeval_X, pow_two]
    exact backwardSq i
  exact RingHom.mem_ker.mp (hker hp)

private def supplied : PointHom scalars Q Stage :=
  letI := PolynomialLocus.scalarAlgebra R scalars Stage
  Ideal.Quotient.liftₐ J backwardPolynomial backwardKills

private theorem supplied_generator (i : Fin 3) : supplied (qgen i) = backwardEntry i := by
  let := PolynomialLocus.scalarAlgebra R scalars Stage
  exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J backwardPolynomial backwardKills)
    (MvPolynomial.X i)).trans (MvPolynomial.aeval_X backwardEntry i)

private abbrev inversePoint : Stage ⟶ Power := rep.homEquiv.symm supplied
private def read (p : Stage ⟶ Power) (i : Fin 3) : R :=
  (p ≫ projection i ≫ diskCoord) PUnit.unit

/-- The forward point evaluates all three original quotient generators. -/
example (i : Fin 3) : forwardPoint (qgen i) PUnit.unit = forwardAxes i :=
  ConcreteCategory.congr_hom (forward_generator i) PUnit.unit

/-- Inverse projections of a separately supplied quotient point retain all three labels. -/
example (i : Fin 3) : read inversePoint i = backwardAxes i := by
  have h := coordinateSquare_homEquiv_symm_coord (Fin 3) scalars supplied i
  exact ConcreteCategory.congr_hom (h.trans (supplied_generator i)) PUnit.unit

private abbrev mixed : P := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
private def topCoeff (z : R) : ℚ := z.snd.snd.snd

private theorem cubic_read : topCoeff (forwardPoint (residue mixed) PUnit.unit) = 30 := by
  let := PolynomialLocus.scalarAlgebra R scalars Stage
  have hm : residue mixed = qgen 0 * qgen 1 * qgen 2 := by
    refine (map_mul residue _ _).trans ?_
    exact congrArg (fun z : Q ↦ z * qgen 2) (map_mul residue _ _)
  have h : forwardPoint (residue mixed) = forwardEntry 0 * forwardEntry 1 * forwardEntry 2 := by
    simp only [hm, map_mul, forward_generator]
  refine (congrArg topCoeff (ConcreteCategory.congr_hom h PUnit.unit)).trans ?_
  change topCoeff (axis0 2 * axis1 3 * axis2 5) = 30
  norm_num [topCoeff, axis0, axis1, axis2, DualNumber.snd_mul, TrivSqZeroExt.fst_mul]

/-- The threefold mixed monomial is nonzero in the value of the original forward point. -/
example : forwardPoint (residue mixed) PUnit.unit ≠ 0 := by
  intro h
  have hz := congrArg topCoeff h
  rw [cubic_read] at hz
  exact (by decide : (30 : ℚ) ≠ 0) hz

end MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumSquareRankThree
