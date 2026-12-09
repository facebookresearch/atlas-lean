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
Truncating the two-variable polynomial algebra at successively smaller orders induces
maps in the opposite direction on represented points. Both routes retain the two
supplied coordinates, while a point with a nonzero mixed cubic cannot come from order two.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTruncationComp

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev W (order : ℕ) := TruncatedPolynomial ℤ order 2
private abbrev X (order : ℕ) (i : Fin 2) := truncatedPolynomialX ℤ order 2 i
private abbrev I := MvPolynomial.idealOfVars (Fin 2) ℤ

private theorem power_le {k l : ℕ} (h : k ≤ l) : I ^ (l + 1) ≤ I ^ (k + 1) :=
  Ideal.pow_le_pow_right (Nat.succ_le_succ h)

private def truncate {k l : ℕ} (h : k ≤ l) : W l →ₐ[ℤ] W k :=
  Ideal.Quotient.factorₐ ℤ (power_le h)

private theorem truncate_X {k l : ℕ} (h : k ≤ l) (i : Fin 2) :
    truncate h (X l i) = X k i :=
  AlgHom.congr_fun (Ideal.Quotient.factorₐ_comp_mk ℤ (power_le h)) (MvPolynomial.X i)

private abbrev R := ZMod 81
private abbrev U := 𝟙_ (Type 0)
private abbrev scalars := Int.castRingHom (U ⟶ R)
private abbrev D (order : ℕ) := higherInfinitesimalsTuple (C := Type) R order 2
private abbrev rep (order : ℕ) := truncatedPolynomialRepresentableBy scalars order 2
private abbrev coordinate (order : ℕ) (i : Fin 2) :=
  higherInfinitesimalsTuple.coord (C := Type) R order 2 i
private abbrev arrow {k l : ℕ} (h : k ≤ l) : D k ⟶ D l :=
  WeilSpectrum.map (rep k) (rep l) (truncate h)

private theorem arrow_coord {k l : ℕ} (h : k ≤ l) (p : U ⟶ D k) (i : Fin 2) :
    (p ≫ arrow h) ≫ coordinate l i = p ≫ coordinate k i := by
  let := PolynomialLocus.scalarAlgebra R scalars U
  rw [← truncatedPolynomial_homEquiv_X scalars l 2 (p ≫ arrow h) i, homEquiv_comp_map]
  change ((rep k).homEquiv p : PointHom scalars (W k) U) (truncate h (X l i)) = _
  rw [truncate_X, truncatedPolynomial_homEquiv_X]

private def oneValue (i : Fin 2) : R := ![9, 18] i
private def oneEntry (i : Fin 2) : U ⟶ R := ↾fun _ ↦ oneValue i
private theorem oneWords (w : Fin 2 → Fin 2) : (∏ i, oneEntry (w i)) = 0 := by
  rw [Fin.prod_univ_two]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦
    (by decide : ∀ i j : Fin 2, oneValue i * oneValue j = 0) (w 0) (w 1)
private def onePoint : U ⟶ D 1 := higherInfinitesimalsTuple.lift R 1 2 oneEntry oneWords

private def read {k : ℕ} (p : U ⟶ D k) (i : Fin 2) : R :=
  (p ≫ coordinate k i) PUnit.unit

private theorem read_one (i : Fin 2) : read onePoint i = oneValue i :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord R 1 2 oneEntry oneWords i)
    PUnit.unit

private theorem read_arrow {k l : ℕ} (h : k ≤ l) (p : U ⟶ D k) (i : Fin 2) :
    read (p ≫ arrow h) i = read p i :=
  ConcreteCategory.congr_hom (arrow_coord h p i) PUnit.unit

private abbrev step₁₂ := arrow (by decide : 1 ≤ 2)
private abbrev step₂₃ := arrow (by decide : 2 ≤ 3)
private abbrev step₁₃ := arrow (by decide : 1 ≤ 3)
private abbrev successive := (onePoint ≫ step₁₂) ≫ step₂₃
private abbrev direct := onePoint ≫ step₁₃

/-- Both successive represented maps retain the actual rank-two coordinates. -/
example : (read successive 0, read successive 1) = (9, 18) := by
  exact Prod.ext
    ((read_arrow (by decide : 2 ≤ 3) _ 0).trans
      ((read_arrow (by decide : 1 ≤ 2) _ 0).trans (read_one 0)))
    ((read_arrow (by decide : 2 ≤ 3) _ 1).trans
      ((read_arrow (by decide : 1 ≤ 2) _ 1).trans (read_one 1)))

/-- The independent direct quotient arrow gives the same two readings. -/
example : (read direct 0, read direct 1) = (9, 18) :=
  Prod.ext ((read_arrow (by decide : 1 ≤ 3) _ 0).trans (read_one 0))
    ((read_arrow (by decide : 1 ≤ 3) _ 1).trans (read_one 1))

private def threeValue (i : Fin 2) : R := ![3, 6] i
private def threeEntry (i : Fin 2) : U ⟶ R := ↾fun _ ↦ threeValue i
private theorem threeWords (w : Fin 4 → Fin 2) : (∏ i, threeEntry (w i)) = 0 := by
  rw [Fin.prod_univ_four]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦
    (by decide : ∀ a b c d : Fin 2, threeValue a * threeValue b * threeValue c * threeValue d = 0)
      (w 0) (w 1) (w 2) (w 3)
private def threePoint : U ⟶ D 3 := higherInfinitesimalsTuple.lift R 3 2 threeEntry threeWords

private theorem read_three (i : Fin 2) : read threePoint i = threeValue i :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord R 3 2 threeEntry threeWords i)
    PUnit.unit

private def mixed {k : ℕ} (p : U ⟶ D k) : R := read p 0 * read p 1 * read p 0

example : (read threePoint 0, read threePoint 1) = (3, 6) ∧ mixed threePoint = 54 := by
  simp only [mixed, read_three]
  decide

/-- A nonzero mixed cubic excludes every order-two point under the represented map. -/
example : ¬ ∃ p : U ⟶ D 2, p ≫ step₂₃ = threePoint := by
  rintro ⟨p, hp⟩
  have values (i : Fin 2) : read p i = threeValue i :=
    (read_arrow (by decide : 2 ≤ 3) p i).symm.trans
      ((congrArg (fun z : U ⟶ D 3 ↦ read z i) hp).trans (read_three i))
  let word : Fin 3 → Fin 2 := ![0, 1, 0]
  have hword := higherInfinitesimalsTuple.prod_coord R 2 2 p word
  rw [Fin.prod_univ_three] at hword
  have h : mixed p = 0 := ConcreteCategory.congr_hom hword PUnit.unit
  simp only [mixed, values] at h
  exact (by decide : threeValue 0 * threeValue 1 * threeValue 0 ≠ 0) h

end MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTruncationComp
