/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.RingTheory.Localization.Basic
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum

/-!
# Relative spectrum of a localization

A generalized point extends across an external localization exactly when it sends the
localized submonoid to units in the ring of generalized elements. These points form a
subpresheaf, and the localization universal property identifies the relative spectrum of
the localization with that subpresheaf.
-/

@[expose] public noncomputable section

namespace CategoryTheory.WeilSpectrum

open MonoidalCategory Opposite
open scoped CommRingObj RingObj

universe u v uk w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uk} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R))
  {A : Type w} [CommRing A] [Algebra k A] (M : Submonoid A)

/-- The subpresheaf of points sending every member of the submonoid to a unit. -/
def invertingSubfunctor : Subfunctor (presheaf scalars A) where
  obj T := {point | ∀ m : M, IsUnit ((point : PointHom scalars A T.unop) m)}
  map {S T} f := by
    let := PolynomialLocus.scalarAlgebra R scalars S.unop
    let := PolynomialLocus.scalarAlgebra R scalars T.unop
    intro point h m
    exact (h m).map (PolynomialLocus.scalarRestriction R scalars f.unop)

variable (L : Type w) [CommRing L] [Algebra k L] [Algebra A L]
  [IsScalarTower k A L] [IsLocalization M L]

/-- Restriction along the localization map is inverse to the localization lift of an
inverting point. -/
def localizationPointEquiv (T : C) : PointHom scalars L T ≃
    (invertingSubfunctor scalars M).toFunctor.obj (op T) := by
  letI := PolynomialLocus.scalarAlgebra R scalars T
  refine
    { toFun := fun point ↦ ⟨point.comp (IsScalarTower.toAlgHom k A L),
        fun m ↦ (IsLocalization.map_units L m).map point⟩
      invFun := fun point ↦ IsLocalization.liftAlgHom (f := point.val) point.property
      left_inv := ?_
      right_inv := ?_ }
  · intro point
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext M
    ext a
    exact IsLocalization.lift_eq _ a
  · intro point
    apply Subtype.ext
    exact AlgHom.ext (fun a ↦ IsLocalization.lift_eq _ a)

/-- The stagewise localization equivalences give an isomorphism of presheaves. -/
def localizationPresheafIso : presheaf scalars L ≅
    (invertingSubfunctor scalars M).toFunctor := by
  refine NatIso.ofComponents (fun T ↦ (localizationPointEquiv scalars M L T.unop).toIso) ?_
  intro S T f
  let := PolynomialLocus.scalarAlgebra R scalars S.unop
  let := PolynomialLocus.scalarAlgebra R scalars T.unop
  apply ConcreteCategory.hom_ext
  intro point
  apply Subtype.ext
  exact AlgHom.ext (fun _ ↦ rfl)

/-- Forgetting the unit condition after the comparison is the existing contravariant spectrum
map of the localization algebra homomorphism. -/
theorem localizationPresheafIso_hom_ι :
    (localizationPresheafIso scalars M L).hom ≫ (invertingSubfunctor scalars M).ι =
      (presheafFunctor scalars).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A L)).op := by
  apply NatTrans.ext
  funext T
  let := PolynomialLocus.scalarAlgebra R scalars T.unop
  apply ConcreteCategory.hom_ext
  intro point
  exact AlgHom.ext (fun _ ↦ rfl)

end CategoryTheory.WeilSpectrum
