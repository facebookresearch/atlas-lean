/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.ComplexShapeSigns
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import MathlibExt.AlgebraicGeometry.EnhancedIndQuotientModels

/-!
# Actual boundedness of the native Ind tensor total complex

This module proves `actual_bounded_tensor_source`: the native signed total
complex of two bounded Ind complexes is literally bounded, with the sum of
the input bounds. The per-degree argument shows every total summand is a
zero object, using additivity of the curried tensor in each variable.

Source: D'Agnolo--Kashiwara1311.2374v2, Sections2.2,3.2--3.3 and4.4;
Kashiwara--Schapira, Ind-sheaves and Categories and Sheaves.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafPushforwardModels
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
open MathlibExt.AlgebraicGeometry.BorderedRealSpaceModels
open MathlibExt.AlgebraicGeometry.BorderedIndDerivedModels

local instance sourceAbelianPreadditive (k : Type) [Field k] (X : TopCat.{0})
    [CompactSheafSource k X] : Preadditive (IndSheaf k X) := Abelian.toPreadditive

attribute [local instance] HasDerivedCategory.standard

/-- A zero Ind object stays zero after applying the curried tensor on the left. -/
private theorem tensorApp_isZero_of_left_isZero (k : Type) [Field k] (X : TopCat.{0})
    [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X) (D : IndTensorSource k X S)
    [TensorCochainSource k X S D] {A : IndSheaf k X}
    (hA : CategoryTheory.Limits.IsZero A) (B : IndSheaf k X) :
    CategoryTheory.Limits.IsZero (((tensorCurried k X S D).obj A).obj B) :=
  CategoryTheory.Limits.IsZero.obj
    (CategoryTheory.Functor.map_isZero (tensorCurried k X S D) hA) B

/-- A zero Ind object stays zero after applying the curried tensor on the right. -/
private theorem tensorApp_isZero_of_right_isZero (k : Type) [Field k] (X : TopCat.{0})
    [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X) (D : IndTensorSource k X S)
    [TensorCochainSource k X S D] (A : IndSheaf k X) {B : IndSheaf k X}
    (hB : CategoryTheory.Limits.IsZero B) :
    CategoryTheory.Limits.IsZero (((tensorCurried k X S D).obj A).obj B) :=
  CategoryTheory.Functor.map_isZero ((tensorCurried k X S D).obj A) hB

/-- The total complex is zero in degrees where every summand is zero. -/
private theorem isZero_total_X_of_forall_isZero (k : Type) [Field k] (X : TopCat.{0})
    [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X) (D : IndTensorSource k X S)
    [TensorCochainSource k X S D] (K L : CochainComplex (IndSheaf k X) ℤ) (n : ℤ)
    (h : ∀ i₁ i₂ : ℤ, ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) ⟨i₁, i₂⟩ = n →
      CategoryTheory.Limits.IsZero
        (((tensorCurried k X S D).obj (K.X i₁)).obj (L.X i₂))) :
    CategoryTheory.Limits.IsZero ((((cochainTensor k X S D).obj K).obj L).X n) := by
  rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero]
  refine HomologicalComplex.mapBifunctor.hom_ext (fun i₁ i₂ hi => ?_)
  exact (h i₁ i₂ hi).eq_of_src _ _

/-- Native totals of two bounded Ind complexes are literally bounded. -/
public theorem actual_bounded_tensor_source (k : Type) [Field k] (X : TopCat.{0})
    [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X) (D : IndTensorSource k X S) [TensorCochainSource k X S D] :
    BoundedTensorSource k X S D := by
  refine ⟨fun K L => ?_⟩
  obtain ⟨a₁, b₁, h₁⟩ := K.property
  obtain ⟨a₂, b₂, h₂⟩ := L.property
  refine ⟨a₁ + a₂, b₁ + b₂, fun n hn => ?_⟩
  refine isZero_total_X_of_forall_isZero k X S D K.obj L.obj n (fun i₁ i₂ hi => ?_)
  have hadd : i₁ + i₂ = n := hi
  rcases hn with hn | hn
  · have hmem : i₁ < a₁ ∨ i₂ < a₂ := by omega
    rcases hmem with hmem | hmem
    · exact tensorApp_isZero_of_left_isZero k X S D (h₁ i₁ (Or.inl hmem)) (L.obj.X i₂)
    · exact tensorApp_isZero_of_right_isZero k X S D (K.obj.X i₁) (h₂ i₂ (Or.inl hmem))
  · have hmem : b₁ < i₁ ∨ b₂ < i₂ := by omega
    rcases hmem with hmem | hmem
    · exact tensorApp_isZero_of_left_isZero k X S D (h₁ i₁ (Or.inr hmem)) (L.obj.X i₂)
    · exact tensorApp_isZero_of_right_isZero k X S D (K.obj.X i₁) (h₂ i₂ (Or.inr hmem))

end WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests
