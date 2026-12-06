/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Retract
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapeAffineLineNonrepresentable

/-!
# Shape nonrepresentability for loci with a split polynomial coordinate

A retract of an affine locus induces a retract of the shapes of its representables.
Representability of the larger shape implies representability of the smaller shape,
because affine loci split idempotents. Choosing a variable in a multivariate polynomial
algebra exhibits the affine line as such a retract.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

universe w

/-- The category of affine loci splits idempotents: commutative real algebras have
all equalizers, and the splitting property passes to the opposite. -/
theorem locus_isIdempotentComplete : IsIdempotentComplete Locus := by
  let : IsIdempotentComplete (CommAlgCat.{0} ℝ) :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2
      (fun _ _ _ ↦ inferInstance)
  exact inferInstanceAs (IsIdempotentComplete (CommAlgCat.{0} ℝ)ᵒᵖ)

/-- A retract of an affine representable presheaf is representable, using the splitting of
its induced Yoneda idempotent in the category of affine loci. -/
theorem isRepresentable_of_affinePresheaf_retract {P Q : Presheaf.{w}}
    (s : Retract P Q) (hQ : Q.IsRepresentable) : P.IsRepresentable := by
  obtain ⟨T, ⟨rep⟩⟩ := hQ
  let e := (Functor.RepresentableBy.equivUliftYonedaIso Q T) rep
  let Y := uliftYoneda.{w} (C := Locus)
  let t : Retract P (Y.obj T) := s.trans (Retract.ofIso e.symm)
  let p : T ⟶ T := Y.preimage (t.r ≫ t.i)
  have hp : Y.map p = t.r ≫ t.i := Y.map_preimage _
  have hidem : p ≫ p = p := by
    apply Y.map_injective
    rw [Y.map_comp, hp]
    simp only [Category.assoc, t.retract_assoc]
  let := locus_isIdempotentComplete
  obtain ⟨W, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split T p hidem
  have hi : Y.map i ≫ Y.map r = 𝟙 (Y.obj W) := by rw [← Y.map_comp, hir, Y.map_id]
  have hr : Y.map r ≫ Y.map i = t.r ≫ t.i := by rw [← Y.map_comp, hri, hp]
  let iso : Y.obj W ≅ P :=
    { hom := Y.map i ≫ t.r
      inv := t.i ≫ Y.map r
      hom_inv_id := by
        calc
          (Y.map i ≫ t.r) ≫ (t.i ≫ Y.map r) = Y.map i ≫ (t.r ≫ t.i) ≫ Y.map r := by
            simp only [Category.assoc]
          _ = Y.map i ≫ (Y.map r ≫ Y.map i) ≫ Y.map r := by rw [hr]
          _ = (Y.map i ≫ Y.map r) ≫ (Y.map i ≫ Y.map r) := by simp only [Category.assoc]
          _ = _ := by rw [hi, Category.id_comp]
      inv_hom_id := by
        calc
          (t.i ≫ Y.map r) ≫ (Y.map i ≫ t.r) = t.i ≫ (Y.map r ≫ Y.map i) ≫ t.r := by
            simp only [Category.assoc]
          _ = t.i ≫ (t.r ≫ t.i) ≫ t.r := by rw [hr]
          _ = (t.i ≫ t.r) ≫ (t.i ≫ t.r) := by simp only [Category.assoc]
          _ = _ := by rw [t.retract, Category.id_comp] }
  exact ((Functor.RepresentableBy.equivUliftYonedaIso P W).symm iso).isRepresentable

/-- Applying the actual Yoneda and shape functors preserves a specified retract of loci. -/
def shapeYonedaRetract {U V : Locus} (s : Retract U V) :
    Retract (infinitesimalShape.obj (uliftYoneda.{w}.obj U))
      (infinitesimalShape.obj (uliftYoneda.{w}.obj V)) :=
  (s.map uliftYoneda).map infinitesimalShape

local notation "Line" => CommAlgCat.of ℝ (Polynomial ℝ)

/-- The shape of any affine locus admitting the affine line as a retract is not representable. -/
theorem not_isRepresentable_shape_of_affineLineRetract {V : Locus}
    (s : Retract (op Line) V) :
    ¬ (infinitesimalShape.obj (uliftYoneda.{w}.obj V)).IsRepresentable := fun h ↦
  not_isRepresentable_shape_affineLine.{w}
    (isRepresentable_of_affinePresheaf_retract (shapeYonedaRetract s) h)

section Polynomial

variable {σ : Type} (s : σ)

/-- Project a multivariate polynomial algebra onto the line by sending the selected
variable to `X` and all other variables to zero. -/
def polynomialCoordinateProjection : MvPolynomial σ ℝ →ₐ[ℝ] Polynomial ℝ := by
  classical
  exact MvPolynomial.aeval (fun i ↦ if i = s then Polynomial.X else 0)

/-- The coordinate projection sends the selected generator to the line generator. -/
@[simp]
theorem polynomialCoordinateProjection_X :
    polynomialCoordinateProjection s (MvPolynomial.X s) = Polynomial.X := by
  classical
  simp [polynomialCoordinateProjection]

/-- The coordinate projection kills any different generator. -/
@[simp]
theorem polynomialCoordinateProjection_X_ne {i : σ} (h : i ≠ s) :
    polynomialCoordinateProjection s (MvPolynomial.X i) = 0 := by
  classical
  simp [polynomialCoordinateProjection, h]

/-- The univariate polynomial algebra is a retract of the multivariate polynomial algebra
by including its generator as the selected variable and then projecting. -/
def polynomialCoordinateRetract : Retract Line (CommAlgCat.of ℝ (MvPolynomial σ ℝ)) where
  i := ofHom (Polynomial.aeval (MvPolynomial.X s))
  r := ofHom (polynomialCoordinateProjection s)
  retract := by
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    change polynomialCoordinateProjection s (Polynomial.aeval (MvPolynomial.X s) Polynomial.X) = _
    rw [Polynomial.aeval_X, polynomialCoordinateProjection_X]
    rfl

/-- On any nonempty small variable type, the shape of the multivariate polynomial locus
is not representable in affine loci. -/
theorem not_isRepresentable_shape_mvPolynomial (σ : Type) [Nonempty σ] :
    ¬ (infinitesimalShape.obj
      (uliftYoneda.{w}.obj (op (CommAlgCat.of ℝ (MvPolynomial σ ℝ))))).IsRepresentable := by
  obtain ⟨s⟩ := ‹Nonempty σ›
  exact not_isRepresentable_shape_of_affineLineRetract (polynomialCoordinateRetract s).op

end Polynomial

end SyntheticDifferentialGeometry.Affine
