/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.CategoryTheory.Tensor.Fusion

/-!
# Pivotal and spherical fusion categories

A pivotal structure identifies every object of a rigid monoidal category with its double right
dual, naturally and compatibly with tensor products. It determines left and right categorical
traces. For fusion categories, sphericality may be checked on the dimensions of simple objects
and makes the two traces agree.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(§4.7, pp. 73–75)][etingof2015tensor].
-/

@[expose] public noncomputable section

namespace WantedExt.Physics.PivotalFusionCategoriesWanted

open CategoryTheory MonoidalCategory

universe u v w

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

private def rightAdjointMateIso {X Y : C} (e : X ≅ Y) : Yᘁ ≅ Xᘁ where
  hom := (e.hom)ᘁ
  inv := (e.inv)ᘁ
  hom_inv_id := by
    rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by
    rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]

private def doubleRightDualTensorIso (X Y : C) : (X ⊗ Y)ᘁᘁ ≅ Xᘁᘁ ⊗ Yᘁᘁ :=
  (rightAdjointMateIso (rightDualTensorIso X Y).symm).trans
    (rightDualTensorIso (Yᘁ) (Xᘁ))

/-- A pivotal structure on a rigid monoidal category is a natural family of isomorphisms from
objects to their double right duals, compatible with the tensor product.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Definition 4.7.7, p. 74)][etingof2015tensor]. -/
public structure PivotalStructure where
  /-- The isomorphism from an object to its double right dual. -/
  app : ∀ X : C, X ≅ Xᘁᘁ
  /-- Naturality of the pivotal isomorphisms. -/
  naturality : ∀ {X Y : C} (f : X ⟶ Y),
    f ≫ (app Y).hom = (app X).hom ≫ (fᘁ)ᘁ
  /-- Compatibility with the canonical tensor-product isomorphism for double duals. -/
  tensor : ∀ X Y : C,
    (app (X ⊗ Y)).hom ≫ (doubleRightDualTensorIso X Y).hom =
      (app X).hom ⊗ₘ (app Y).hom

namespace PivotalStructure

/-- The left categorical trace of an endomorphism in a pivotal category.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Definition 4.7.1, (4.8), pp. 73–74)][etingof2015tensor]. -/
public def leftTrace (j : PivotalStructure (C := C)) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (Xᘁ) ≫ ((f ≫ (j.app X).hom) ⊗ₘ 𝟙 (Xᘁ)) ≫ ε_ (Xᘁ) (Xᘁᘁ)

/-- The right categorical trace of an endomorphism in a pivotal category.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Definition 4.7.1, (4.9), p. 74)][etingof2015tensor]. -/
public def rightTrace (j : PivotalStructure (C := C)) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (Xᘁ) (Xᘁᘁ) ≫ (𝟙 (Xᘁ) ⊗ₘ ((j.app X).inv ≫ f)) ≫ ε_ X (Xᘁ)

/-- The left categorical dimension of an object in a pivotal category.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Definition 4.7.11, p. 74)][etingof2015tensor]. -/
public def leftDimension (j : PivotalStructure (C := C)) (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  j.leftTrace (𝟙 X)

/-- The right categorical dimension of an object in a pivotal category.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Definition 4.7.1, (4.9), and Definition 4.7.11, p. 74)][etingof2015tensor]. -/
public def rightDimension (j : PivotalStructure (C := C)) (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  j.rightTrace (𝟙 X)

/-- A pivotal structure is spherical when every object has the same left dimension as its dual.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Definition 4.7.14, p. 75)][etingof2015tensor]. -/
public def IsSpherical (j : PivotalStructure (C := C)) : Prop :=
  ∀ X : C, j.leftDimension X = j.leftDimension (Xᘁ)

end PivotalStructure

end Rigid

section Fusion

variable {C : Type u} [Category.{v} C]

namespace PivotalStructure

/-- For a fusion category over an algebraically closed field, sphericality is equivalent to
equality of the left and right traces on every endomorphism.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Definition 4.7.14 and Theorem 4.7.15, p. 75)][etingof2015tensor]. The book's standing
convention (§1.1, p. 1) is that fields are algebraically closed; the proof of Theorem 4.7.15
uses it through Schur's lemma. -/
public theorem_wanted isSpherical_iff_trace_eq (k : Type w) [Field k]
    [IsAlgClosed k] [MetaMathlibExt.Fusion k C] (j : PivotalStructure (C := C)) :
    j.IsSpherical ↔ ∀ (X : C) (f : X ⟶ X), j.leftTrace f = j.rightTrace f

/-- In a fusion category over an algebraically closed field, sphericality can be checked by
comparing the left and right dimensions of simple objects.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Definition 4.7.14 and Theorem 4.7.15, p. 75)][etingof2015tensor]. -/
public theorem_wanted isSpherical_iff_simple_left_eq_right (k : Type w) [Field k]
    [IsAlgClosed k] [MetaMathlibExt.Fusion k C] (j : PivotalStructure (C := C)) :
    j.IsSpherical ↔
      ∀ X : C, CategoryTheory.Simple X → j.leftDimension X = j.rightDimension X

/-- In a fusion category over an algebraically closed field, sphericality can be checked by
comparing the left dimensions of each simple object and its dual.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Definition 4.7.14, p. 75)][etingof2015tensor]. -/
public theorem_wanted isSpherical_iff_simple_dual_dimensions (k : Type w) [Field k]
    [IsAlgClosed k] [MetaMathlibExt.Fusion k C] (j : PivotalStructure (C := C)) :
    j.IsSpherical ↔
      ∀ X : C, CategoryTheory.Simple X → j.leftDimension X = j.leftDimension (Xᘁ)

/-- The categorical trace in a spherical fusion category is cyclic on the endomorphisms of an
object.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Proposition 4.7.3(4) and Theorem 4.7.15, pp. 74–75)][etingof2015tensor]. -/
public theorem_wanted trace_cyclic (k : Type w) [Field k] [MetaMathlibExt.Fusion k C]
    (j : PivotalStructure (C := C)) (hj : j.IsSpherical) {X : C}
    (h g : X ⟶ X) :
    j.leftTrace (h ≫ g) = j.leftTrace (g ≫ h)

/-- The categorical trace in a spherical fusion category is multiplicative on tensor products.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Proposition 4.7.3(3), p. 74)][etingof2015tensor]. -/
public theorem_wanted trace_tensor (k : Type w) [Field k] [MetaMathlibExt.Fusion k C]
    (j : PivotalStructure (C := C)) (hj : j.IsSpherical) {X Y : C}
    (f : X ⟶ X) (g : Y ⟶ Y) :
    j.leftTrace (f ⊗ₘ g) = j.leftTrace f ≫ j.leftTrace g

end PivotalStructure

end Fusion

end WantedExt.Physics.PivotalFusionCategoriesWanted
