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

/-!
The order-two, two-variable truncated polynomial algebra has a nonzero mixed quadratic
and a zero mixed cubic. Reading the coordinates of an independently specified external
algebra point distinguishes these values, and distinguishes its restrictions to the two
points of a Boolean parameter.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped CommRingObj RingObj

namespace WeilSpectrumTruncatedPolynomialTests

open WeilSpectrum

private abbrev I := MvPolynomial.idealOfVars (Fin 2) ℤ
private abbrev A := MvPolynomial (Fin 2) ℤ ⧸ I ^ 3
private abbrev X (i : Fin 2) : A := Ideal.Quotient.mkₐ ℤ (I ^ 3) (MvPolynomial.X i)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev scalars := Int.castRingHom (𝟙_ (Type 0) ⟶ A)

private def augmentation : A →+* ℤ :=
  Ideal.Quotient.lift _ MvPolynomial.constantCoeff (by
    intro p hp
    change p.coeff 0 = 0
    by_contra hn
    have hd := (MvPolynomial.mem_pow_idealOfVars_iff 3 p).mp hp 0
      (MvPolynomial.mem_support_iff.mpr hn)
    simp at hd)

private def varyingRingHom : A →+* (Bool ⟶ A) where
  toFun p := ↾fun b ↦ if b then p else (augmentation p : A)
  map_zero' := by
    apply ConcreteCategory.hom_ext
    intro b
    change (if b then (0 : A) else (augmentation 0 : A)) = 0
    cases b <;> simp
  map_one' := by
    apply ConcreteCategory.hom_ext
    intro b
    change (if b then (1 : A) else (augmentation 1 : A)) = 1
    cases b <;> simp
  map_add' p q := by
    apply ConcreteCategory.hom_ext
    intro b
    change (if b then p + q else (augmentation (p + q) : A)) =
      (if b then p else (augmentation p : A)) + (if b then q else (augmentation q : A))
    cases b <;> simp
  map_mul' p q := by
    apply ConcreteCategory.hom_ext
    intro b
    change (if b then p * q else (augmentation (p * q) : A)) =
      (if b then p else (augmentation p : A)) * (if b then q else (augmentation q : A))
    cases b <;> simp

private def externalPoint : PointHom scalars A Bool := by
  letI := PolynomialLocus.scalarAlgebra A scalars Bool
  exact { varyingRingHom with
    commutes' := fun m ↦ DFunLike.congr_fun
      (Subsingleton.elim (varyingRingHom.comp (algebraMap ℤ A)) (algebraMap ℤ (Bool ⟶ A))) m }

private abbrev locusPoint : Bool ⟶ higherInfinitesimalsTuple (C := Type) A 2 2 :=
  (truncatedPolynomialRepresentableBy scalars 2 2).homEquiv.symm externalPoint

private abbrev coordinate (i : Fin 2) : Bool ⟶ A :=
  locusPoint ≫ higherInfinitesimalsTuple.coord A 2 2 i

private theorem externalPoint_X (i : Fin 2) (b : Bool) :
    externalPoint (X i) b = if b then X i else 0 := by
  cases b
  · change (augmentation (X i) : A) = 0
    have h : augmentation (X i) = 0 := by
      change MvPolynomial.constantCoeff (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) = 0
      exact MvPolynomial.constantCoeff_X ℤ i
    rw [h, Int.cast_zero]
  · rfl

private theorem mixed_ne_zero : X 0 * X 1 ≠ 0 := by
  intro h
  have hm : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 ∈ I ^ 3 :=
    Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_mul (Ideal.Quotient.mk (I ^ 3)) _ _).trans h)
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hm
  let d := Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1
  have hd : (3 : ℕ) ≤ d.degree :=
    (MvPolynomial.monomial_mem_pow_idealOfVars_iff 3 d (by decide : (1 : ℤ) ≠ 0)).mp hm
  simp [d, map_add] at hd

private theorem mixed_cubic_zero : X 0 * X 1 * X 0 = 0 := by
  have hX (i : Fin 2) : (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ∈ I :=
    Ideal.subset_span ⟨i, rfl⟩
  have hp := Ideal.mul_mem_mul (Ideal.mul_mem_mul (hX 0) (hX 1)) (hX 0)
  have hq : Ideal.Quotient.mk (I ^ 3)
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 * MvPolynomial.X 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [pow_succ] using hp)
  simpa only [map_mul, X, Ideal.Quotient.mkₐ_eq_mk] using hq

/-- Both mixed words are evaluated at the actual inverse locus point of the external algebra
map. The quadratic term survives and the cubic term vanishes. -/
example : coordinate 0 true * coordinate 1 true ≠ 0 ∧
    coordinate 0 true * coordinate 1 true * coordinate 0 true = 0 := by
  have hx (i : Fin 2) : coordinate i true = X i :=
    (congrArg (fun g : Bool ⟶ A ↦ g true)
      (truncatedPolynomial_homEquiv_symm_coord scalars 2 2 externalPoint i)).trans
        (externalPoint_X i true)
  rw [hx 0, hx 1]
  exact ⟨mixed_ne_zero, mixed_cubic_zero⟩

private def pick (b : Bool) : 𝟙_ (Type 0) ⟶ Bool := ↾fun _ ↦ b

/-- Restricting in the actual spectrum presheaf and then using the inverse representation
reads the distinct zero and nonzero mixed values on the two Boolean points. -/
example (b : Bool) :
    let p := (WeilSpectrum.presheaf scalars A).map (pick b).op externalPoint
    let d := (truncatedPolynomialRepresentableBy scalars 2 2).homEquiv.symm p
    (d ≫ higherInfinitesimalsTuple.coord A 2 2 0) PUnit.unit *
      (d ≫ higherInfinitesimalsTuple.coord A 2 2 1) PUnit.unit =
        if b then X 0 * X 1 else 0 := by
  dsimp only
  have hx (i : Fin 2) :
      let p := (WeilSpectrum.presheaf scalars A).map (pick b).op externalPoint
      ((truncatedPolynomialRepresentableBy scalars 2 2).homEquiv.symm p ≫
        higherInfinitesimalsTuple.coord A 2 2 i) PUnit.unit = if b then X i else 0 := by
    dsimp only
    rw [truncatedPolynomial_homEquiv_symm_coord, WeilSpectrum.presheaf_map_apply]
    exact externalPoint_X i b
  rw [hx 0, hx 1]
  cases b <;> simp

end WeilSpectrumTruncatedPolynomialTests
