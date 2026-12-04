/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.ReedyStructure
public import MathlibExt.AlgebraicTopology.SimplicialObject.ReedyFactorization.Historical
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import MathlibExt.CategoryTheory.Reedy.FiniteBoundaries

/-!
# Finite Reedy boundaries for simplex diagrams

Use the simplex length as degree, with monomorphisms the direct maps and
epimorphisms the inverse maps. The factor field uses the epi–image–mono
factorization. Both the simplex category and its opposite have finite latching
and matching categories, including empty boundaries in degree zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Simplicial

namespace SimplexCategory

/-- The simplex Reedy structure with the epi–image–mono choice of factorization. -/
def reedy : CategoryTheory.ReedyStructure SimplexCategory ℕ :=
  { CategoryTheory.ReedyStructure.ofCanonical reedyStructure with
    factor := fun {_ _} f =>
      SimplicialObject.ReedyR4OneDegreeFunctorPreflight.canonicalSimplexFactor f.op }

/-- Compatibility name for the canonical Reedy structure on simplicial objects. -/
abbrev reedyOp : CategoryTheory.ReedyStructure SimplexCategoryᵒᵖ ℕ :=
  SimplicialObject.reedyStructure

/-- The original simplex length is the actual Reedy degree. -/
@[simp]
theorem reedy_degree (i : SimplexCategory) : reedy.degree i = i.len := rfl

/-- Original simplex monomorphisms are exactly the direct maps. -/
@[simp]
theorem reedy_direct {i j : SimplexCategory} (f : i ⟶ j) : reedy.direct f ↔ Mono f := Iff.rfl

/-- Original simplex epimorphisms are exactly the inverse maps. -/
@[simp]
theorem reedy_inverse {i j : SimplexCategory} (f : i ⟶ j) : reedy.inverse f ↔ Epi f := Iff.rfl

/-- The actual Reedy middle simplex is the original image simplex. -/
@[simp]
theorem reedy_factor_middle {i j : SimplexCategory} (f : i ⟶ j) :
    (reedy.factor f).middle = image f := rfl

/-- The actual Reedy inverse arrow is the original image factor. -/
@[simp]
theorem reedy_factor_inverseMap {i j : SimplexCategory} (f : i ⟶ j) :
    (reedy.factor f).inverseMap = factorThruImage f := rfl

/-- The actual Reedy direct arrow is the original image inclusion. -/
@[simp]
theorem reedy_factor_directMap {i j : SimplexCategory} (f : i ⟶ j) :
    (reedy.factor f).directMap = image.ι f := rfl

/-- Every original opposite simplex Hom type is finite by its original unop function. -/
instance finiteOpHom (i j : SimplexCategoryᵒᵖ) : Finite (i ⟶ j) :=
  Finite.of_injective (fun f : i ⟶ j => f.unop) (fun _ _ h => Quiver.Hom.unop_inj h)

/-- The original simplex degree downset is finite at every actual degree. -/
instance finiteReedyBelow (n : ℕ) : Finite (reedy.BelowDegree n) :=
  Finite.of_injective (fun i => (⟨i.val.len, i.property⟩ : Fin n)) (by
    intro i j h
    apply Subtype.ext
    exact SimplexCategory.ext (congrArg Fin.val h))

/-- The opposite simplex degree downset is finite at every actual degree. -/
instance finiteReedyOpBelow (n : ℕ) : Finite (SimplicialObject.reedyStructure.BelowDegree n) :=
  Finite.of_injective (fun i => (⟨i.val.unop.len, i.property⟩ : Fin n)) (by
    intro i j h
    apply Subtype.ext
    apply Opposite.unop_injective
    exact SimplexCategory.ext (congrArg Fin.val h))

/-- The actual cosimplicial latching category is a finite category. -/
instance reedyLatchingFinCategory (j : SimplexCategory) : FinCategory (reedy.Latching j) where
  fintypeObj := Fintype.ofFinite _
  fintypeHom _ _ := Fintype.ofFinite _

/-- The actual cosimplicial matching category is a finite category. -/
instance reedyMatchingFinCategory (j : SimplexCategory) : FinCategory (reedy.Matching j) where
  fintypeObj := Fintype.ofFinite _
  fintypeHom _ _ := Fintype.ofFinite _

/-- The actual simplicial latching category is a finite category. -/
instance reedyOpLatchingFinCategory (j : SimplexCategoryᵒᵖ) :
    FinCategory (SimplicialObject.reedyStructure.Latching j) where
  fintypeObj := Fintype.ofFinite _
  fintypeHom _ _ := Fintype.ofFinite _

/-- The actual simplicial matching category is a finite category. -/
instance reedyOpMatchingFinCategory (j : SimplexCategoryᵒᵖ) :
    FinCategory (SimplicialObject.reedyStructure.Matching j) where
  fintypeObj := Fintype.ofFinite _
  fintypeHom _ _ := Fintype.ofFinite _

/-- The original degree-zero cosimplicial latching category is empty. -/
instance reedyLatchingZeroIsEmpty : IsEmpty (reedy.Latching ⦋0⦌) :=
  reedy.latching_isEmpty_of_degree_eq_bot ⦋0⦌ rfl

/-- The original degree-zero cosimplicial matching category is empty. -/
instance reedyMatchingZeroIsEmpty : IsEmpty (reedy.Matching ⦋0⦌) :=
  reedy.matching_isEmpty_of_degree_eq_bot ⦋0⦌ rfl

/-- The original degree-zero simplicial latching category is empty. -/
instance reedyOpLatchingZeroIsEmpty :
    IsEmpty (SimplicialObject.reedyStructure.Latching (.op ⦋0⦌)) :=
  SimplicialObject.reedyStructure.latching_isEmpty_of_degree_eq_bot (.op ⦋0⦌) rfl

/-- The original degree-zero simplicial matching category is empty. -/
instance reedyOpMatchingZeroIsEmpty :
    IsEmpty (SimplicialObject.reedyStructure.Matching (.op ⦋0⦌)) :=
  SimplicialObject.reedyStructure.matching_isEmpty_of_degree_eq_bot (.op ⦋0⦌) rfl

end SimplexCategory
