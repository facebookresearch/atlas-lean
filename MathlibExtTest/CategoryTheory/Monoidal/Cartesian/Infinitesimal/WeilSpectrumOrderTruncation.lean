/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTruncatedPolynomial
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
The quotient projection from order two to order one in one variable induces a
relative spectrum map in the opposite direction. Over `ℤ/64ℤ` it preserves
the square-zero coordinate `8`; the cube-zero coordinate `4` has no preimage.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace WeilSpectrumOrderTruncationTest

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev W (order : ℕ) := TruncatedPolynomial ℤ order 1
private abbrev X (order : ℕ) := truncatedPolynomialX ℤ order 1 0
private abbrev I := MvPolynomial.idealOfVars (Fin 1) ℤ

private theorem ideal_le : I ^ (2 + 1) ≤ I ^ (1 + 1) :=
  Ideal.pow_le_pow_right (by decide)

private def truncate : W 2 →ₐ[ℤ] W 1 := Ideal.Quotient.factorₐ ℤ ideal_le

private theorem truncate_X : truncate (X 2) = X 1 :=
  AlgHom.congr_fun (Ideal.Quotient.factorₐ_comp_mk ℤ ideal_le) (MvPolynomial.X 0)

private abbrev R := ZMod 64
private abbrev U := 𝟙_ (Type 0)
private abbrev scalars := Int.castRingHom (U ⟶ R)
private abbrev D (order : ℕ) := higherInfinitesimalsTuple (C := Type) R order 1
private abbrev rep (order : ℕ) := truncatedPolynomialRepresentableBy scalars order 1
private abbrev coord (order : ℕ) := higherInfinitesimalsTuple.coord (C := Type) R order 1 0
private abbrev induced : D 1 ⟶ D 2 := WeilSpectrum.map (rep 1) (rep 2) truncate

private theorem induced_coord {T : Type} (p : T ⟶ D 1) :
    (p ≫ induced) ≫ coord 2 = p ≫ coord 1 := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  rw [← truncatedPolynomial_homEquiv_X scalars 2 1 (p ≫ induced) 0, homEquiv_comp_map]
  change ((rep 1).homEquiv p : PointHom scalars (W 1) T) (truncate (X 2)) = _
  rw [truncate_X, truncatedPolynomial_homEquiv_X]

private def value (a : R) (_ : Fin 1) : U ⟶ R := ↾fun _ ↦ a

private theorem one_words (word : Fin (1 + 1) → Fin 1) : (∏ i, value 8 (word i)) = 0 := by
  rw [Fin.prod_univ_two]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ (by decide : (8 : R) * 8 = 0)

private theorem two_words (word : Fin (2 + 1) → Fin 1) : (∏ i, value 4 (word i)) = 0 := by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ (by decide : (4 : R) * 4 * 4 = 0)

private def onePoint : U ⟶ D 1 := higherInfinitesimalsTuple.lift R 1 1 (value 8) one_words
private def twoPoint : U ⟶ D 2 := higherInfinitesimalsTuple.lift R 2 1 (value 4) two_words

private theorem one_coord : onePoint ≫ coord 1 = value 8 0 :=
  higherInfinitesimalsTuple.lift_coord R 1 1 _ _ 0

example : ((onePoint ≫ induced) ≫ coord 2) PUnit.unit = 8 :=
  ConcreteCategory.congr_hom ((induced_coord onePoint).trans one_coord) PUnit.unit

private theorem two_read : (twoPoint ≫ coord 2) PUnit.unit = 4 :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord R 2 1 (value 4) two_words 0)
    PUnit.unit

private theorem two_square : ((twoPoint ≫ coord 2) PUnit.unit) ^ 2 = 16 := by
  rw [two_read]
  decide

example : (twoPoint ≫ coord 2) PUnit.unit = 4 ∧ ((twoPoint ≫ coord 2) PUnit.unit) ^ 2 = 16 :=
  ⟨two_read, two_square⟩

/-- The cube-zero point with coordinate `4` lies outside the image of the represented map. -/
example : ¬ ∃ p : U ⟶ D 1, p ≫ induced = twoPoint := by
  rintro ⟨p, hp⟩
  have h := (induced_coord p).symm.trans (congrArg (fun q : U ⟶ D 2 ↦ q ≫ coord 2) hp)
  have hz := higherInfinitesimalsTuple.coord_pow R 1 1 p (0 : Fin 1)
  change (p ≫ coord 1) ^ 2 = 0 at hz
  rw [h, pow_two] at hz
  have hread := ConcreteCategory.congr_hom hz PUnit.unit
  change (twoPoint ≫ coord 2) PUnit.unit * (twoPoint ≫ coord 2) PUnit.unit = 0 at hread
  have hpow : ((twoPoint ≫ coord 2) PUnit.unit) ^ 2 = 0 := (pow_two _).trans hread
  rw [two_square] at hpow
  exact (by decide : (16 : R) ≠ 0) hpow

end WeilSpectrumOrderTruncationTest
