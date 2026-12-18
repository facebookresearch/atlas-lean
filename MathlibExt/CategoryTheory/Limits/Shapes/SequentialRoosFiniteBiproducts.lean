/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosRetracts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Finite biproducts of the original Roos cokernel maps

Additivity of the existing Roos cokernel functor supplies its native finite
biproduct comparison isomorphism. The comparison retains the original
cokernel quotient, summand inclusions and coefficient maps. Vanishing is
equivalent to vanishing on every summand; equivalently the original difference
is epi exactly when every summand difference is epi.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    {J : Type w} [Finite J] (A : J → ℕᵒᵖ ⥤ C)

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

local instance sequentialLimOneFunctor_preservesFiniteShape :
    PreservesBiproductsOfShape J (sequentialLimOneFunctor (C := C)) where
  preserves {f} :=
    { preserves := fun {b} hb => by
        letI : Fintype J := Fintype.ofFinite J
        exact ⟨CategoryTheory.Limits.isBilimitOfTotal _ (by
          change (∑ j : J, (sequentialLimOneFunctor (C := C)).map (b.π j) ≫
            (sequentialLimOneFunctor (C := C)).map (b.ι j)) =
              𝟙 ((sequentialLimOneFunctor (C := C)).obj b.pt)
          simp_rw [← (sequentialLimOneFunctor (C := C)).map_comp]
          erw [← (sequentialLimOneFunctor (C := C)).map_sum,
            ← (sequentialLimOneFunctor (C := C)).map_id, IsBilimit.total hb])⟩ }

/-- The native finite-biproduct Iso retains every original Roos quotient projection. -/
@[reassoc]
theorem sequentialLimOne_biproduct_π (j : J) :
    sequentialLimOneπ (biproduct A) ≫
        ((sequentialLimOneFunctor (C := C)).mapBiproduct A).hom ≫
        biproduct.π (fun j => sequentialLimOne (A j)) j =
      sequentialProductMap (biproduct.π A j) ≫ sequentialLimOneπ (A j) := by
  simp only [Functor.mapBiproduct_hom, Category.assoc]
  erw [biproduct.lift_π]
  exact sequentialLimOneπ_comp_map (biproduct.π A j)

/-- Its inverse retains the original summand inclusion after the same quotient. -/
@[reassoc]
theorem sequentialLimOne_biproduct_ι (j : J) :
    sequentialLimOneπ (A j) ≫ biproduct.ι (fun j => sequentialLimOne (A j)) j ≫
        ((sequentialLimOneFunctor (C := C)).mapBiproduct A).inv =
      sequentialProductMap (biproduct.ι A j) ≫ sequentialLimOneπ (biproduct A) := by
  simp only [Functor.mapBiproduct_inv, Category.assoc]
  erw [biproduct.ι_desc]
  exact sequentialLimOneπ_comp_map (biproduct.ι A j)

/-- Arbitrary summand coefficients preserve the native comparison and original cokernel maps. -/
@[reassoc]
theorem sequentialLimOne_biproduct_coefficient {B : J → ℕᵒᵖ ⥤ C}
    (α : ∀ j, A j ⟶ B j) :
    sequentialLimOneMap (biproduct.map α) ≫
        ((sequentialLimOneFunctor (C := C)).mapBiproduct B).hom =
      ((sequentialLimOneFunctor (C := C)).mapBiproduct A).hom ≫
        biproduct.map (fun j => sequentialLimOneMap (α j)) := by
  apply biproduct.hom_ext
  intro j
  let F := sequentialLimOneFunctor (C := C)
  change (F.map (biproduct.map α) ≫ (F.mapBiproduct B).hom) ≫
      biproduct.π (fun j => F.obj (B j)) j =
    ((F.mapBiproduct A).hom ≫ biproduct.map (fun j => F.map (α j))) ≫
      biproduct.π (fun j => F.obj (B j)) j
  have hA : (F.mapBiproduct A).hom ≫ biproduct.π (fun j => F.obj (A j)) j =
      F.map (biproduct.π A j) := by
    rw [Functor.mapBiproduct_hom, biproduct.lift_π]
  have hB : (F.mapBiproduct B).hom ≫ biproduct.π (fun j => F.obj (B j)) j =
      F.map (biproduct.π B j) := by
    rw [Functor.mapBiproduct_hom, biproduct.lift_π]
  rw [Category.assoc (F.mapBiproduct A).hom
      (biproduct.map (fun j => F.map (α j))) (biproduct.π (fun j => F.obj (B j)) j),
    biproduct.map_π,
    Category.assoc (F.map (biproduct.map α)) (F.mapBiproduct B).hom
      (biproduct.π (fun j => F.obj (B j)) j), hB]
  calc
    F.map (biproduct.map α) ≫ F.map (biproduct.π B j) =
        F.map (biproduct.π A j) ≫ F.map (α j) := by
      rw [← F.map_comp, biproduct.map_π, F.map_comp]
    _ = (F.mapBiproduct A).hom ≫
        biproduct.π (fun j => F.obj (A j)) j ≫ F.map (α j) := by
      simpa only [Category.assoc] using
        (congrArg (fun f => f ≫ F.map (α j)) hA).symm

/-- A finite direct sum has zero original Roos cokernel exactly when every summand does. -/
theorem sequentialLimOne_biproduct_isZero_iff :
    IsZero (sequentialLimOne (biproduct A)) ↔ ∀ j, IsZero (sequentialLimOne (A j)) := by
  constructor
  · intro h j
    exact sequentialLimOne_isZero_of_retract ((biproduct.bicone A).retract j) h
  · intro h
    let f : J → C := fun j => sequentialLimOne (A j)
    have hf : IsZero (Discrete.functor f) := Functor.isZero _ (fun j => h j.as)
    have hz : IsZero (biproduct f) := (biproduct.isLimit f).isZero_pt hf
    exact hz.of_iso ((sequentialLimOneFunctor (C := C)).mapBiproduct A)

/-- Epimorphy of the actual difference is equivalent to epimorphy on all finite summands. -/
theorem sequentialDifference_biproduct_epi_iff :
    Epi (sequentialDifference (biproduct A)) ↔ ∀ j, Epi (sequentialDifference (A j)) := by
  simpa only [Preadditive.epi_iff_isZero_cokernel, sequentialLimOne] using
    sequentialLimOne_biproduct_isZero_iff A

end CategoryTheory.Limits
