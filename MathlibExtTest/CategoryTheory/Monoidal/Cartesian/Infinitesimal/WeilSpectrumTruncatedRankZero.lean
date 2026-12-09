/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTruncatedPolynomial
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Two different Boolean-parameter points of a one-variable truncated spectrum have the
same image in the no-coordinate locus, whose algebra points still read the original scalars. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory WeilSpectrum
open scoped CommRingObj RingObj

namespace WeilSpectrumTruncatedRankZeroTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 8
private abbrev scalars := Int.castRingHom (𝟙_ (Type 0) ⟶ R)
private abbrev A₀ := TruncatedPolynomial ℤ 2 0
private abbrev A₁ := TruncatedPolynomial ℤ 2 1
private abbrev D₀ := higherInfinitesimalsTuple R 2 0
private abbrev D₁ := higherInfinitesimalsTuple R 2 1
private abbrev rep₀ := truncatedPolynomialRepresentableBy scalars 2 0
private abbrev rep₁ := truncatedPolynomialRepresentableBy scalars 2 1

private theorem zeroVariables : MvPolynomial.idealOfVars (Fin 0) ℤ = ⊥ := by
  apply le_bot_iff.mp
  apply Ideal.span_le.mpr
  rintro _ ⟨i, _⟩
  exact Fin.elim0 i

private def scalarInclusion : A₀ →ₐ[ℤ] A₁ :=
  Ideal.Quotient.liftₐ _
    ((Algebra.ofId ℤ A₁).comp (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toAlgHom) (by
      intro p hp
      rw [zeroVariables, Ideal.bot_pow (by decide), Ideal.mem_bot] at hp
      rw [hp, map_zero])

private def forgetCoordinates : D₁ ⟶ D₀ := WeilSpectrum.map rep₁ rep₀ scalarInclusion

private def entries (yes no : R) : Fin 1 → (Bool ⟶ R) :=
  fun _ ↦ ↾fun b ↦ if b then yes else no

private def point (yes no : R) (hy : yes * yes * yes = 0) (hn : no * no * no = 0) : Bool ⟶ D₁ :=
  higherInfinitesimalsTuple.lift R 2 1 (entries yes no) (fun w ↦ by
    rw [Fin.prod_univ_three]
    apply ConcreteCategory.hom_ext
    intro b
    cases b
    · exact hn
    · exact hy)

private abbrev first := point 2 4 (by decide) (by decide)
private abbrev second := point 6 2 (by decide) (by decide)

private theorem read_point (yes no : R) (hy : yes * yes * yes = 0) (hn : no * no * no = 0) :
    point yes no hy hn ≫ higherInfinitesimalsTuple.coord R 2 1 0 = entries yes no 0 :=
  higherInfinitesimalsTuple.lift_coord R 2 1 _ _ 0

example : (first ≫ higherInfinitesimalsTuple.coord R 2 1 0) true = (2 : R) ∧
    (first ≫ higherInfinitesimalsTuple.coord R 2 1 0) false = (4 : R) := by
  rw [read_point]
  exact ⟨rfl, rfl⟩

example : (second ≫ higherInfinitesimalsTuple.coord R 2 1 0) true = (6 : R) ∧
    (second ≫ higherInfinitesimalsTuple.coord R 2 1 0) false = (2 : R) := by
  rw [read_point]
  exact ⟨rfl, rfl⟩

example : first ≠ second := by
  intro h
  have hc := congrArg (fun p : Bool ⟶ D₁ ↦ (p ≫ higherInfinitesimalsTuple.coord R 2 1 0) true) h
  change (first ≫ higherInfinitesimalsTuple.coord R 2 1 0) true =
    (second ≫ higherInfinitesimalsTuple.coord R 2 1 0) true at hc
  rw [read_point, read_point] at hc
  exact (by decide : (2 : R) ≠ 6) hc

example : first ≫ forgetCoordinates = second ≫ forgetCoordinates :=
  higherInfinitesimalsTuple.hom_ext R 2 0 (fun i ↦ Fin.elim0 i)

private abbrev scalarResidue : A₀ :=
  Ideal.Quotient.mkₐ ℤ (MvPolynomial.idealOfVars (Fin 0) ℤ ^ 3) (MvPolynomial.C 5)

private theorem readScalar (p : Bool ⟶ D₀) (b : Bool) :
    (rep₀.homEquiv p : PointHom scalars A₀ Bool) scalarResidue b = (5 : R) := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  let a : PointHom scalars A₀ Bool := rep₀.homEquiv p
  have h : a scalarResidue = algebraMap ℤ (Bool ⟶ R) 5 := a.commutes 5
  exact ConcreteCategory.congr_hom h b

example :
    (rep₀.homEquiv (first ≫ forgetCoordinates) : PointHom scalars A₀ Bool) scalarResidue true =
      (5 : R) ∧
    (rep₀.homEquiv (first ≫ forgetCoordinates) : PointHom scalars A₀ Bool) scalarResidue false =
      (5 : R) := ⟨readScalar _ true, readScalar _ false⟩

example :
    (rep₀.homEquiv (second ≫ forgetCoordinates) : PointHom scalars A₀ Bool) scalarResidue true =
      (5 : R) ∧
    (rep₀.homEquiv (second ≫ forgetCoordinates) : PointHom scalars A₀ Bool) scalarResidue false =
      (5 : R) := ⟨readScalar _ true, readScalar _ false⟩

end WeilSpectrumTruncatedRankZeroTests
