/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import MathlibExt.CategoryTheory.Differential.LeftAdditive

/-!
# Left-additive categories from commutative monoid objects

Chosen commutative additive monoid objects on every object determine hom-set sums by
`f + g = ⟨f,g⟩ ≫ σ` and zeros by `0 = toUnit ≫ ζ`. Precomposition preserves these
operations. If the product projections preserve the object monoid structures, the resulting
category is cartesian left-additive. The canonical object monoids of this hom-set structure
recover the original object additions.

## References

* R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*,
  Theory and Applications of Categories 22 (2009), no. 23, 622–672, Proposition 1.2.2.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [∀ X : C, AddMonObj X] [∀ X : C, IsCommAddMonObj X]

/-- Chosen commutative additive monoid objects define a left-additive hom-set structure with
`f + g = ⟨f,g⟩ ≫ σ` and `0 = toUnit ≫ ζ`. -/
@[instance_reducible]
def LeftAdditive.ofAddMonoidObjects : LeftAdditive C where
  homMonoid X Y := Hom.addCommMonoid
  comp_add f g h := by
    change f ≫ (lift g h ≫ σ) = lift (f ≫ g) (f ≫ h) ≫ σ
    rw [← Category.assoc, comp_lift]
  comp_zero f := by
    change f ≫ (toUnit _ ≫ ζ) = toUnit _ ≫ ζ
    rw [← Category.assoc, comp_toUnit]

/-- The rebuilt hom-set sum is object addition after pairing. -/
lemma LeftAdditive.ofAddMonoidObjects_add {T X : C} (f g : T ⟶ X) :
    letI := LeftAdditive.ofAddMonoidObjects (C := C)
    f + g = lift f g ≫ σ[X] := rfl

private lemma additive_of_addMonHom {X Y : C} (f : X ⟶ Y) [IsAddMonHom f] :
    letI := LeftAdditive.ofAddMonoidObjects (C := C)
    IsAdditive f := by
  let := LeftAdditive.ofAddMonoidObjects (C := C)
  constructor
  · intro T a b
    exact (IsAddMonHom.addMonoidHom f T).map_add a b
  · intro T
    exact (IsAddMonHom.addMonoidHom f T).map_zero

/-- If the product projections preserve the chosen object zero and addition, the hom-set
structure from these objects is cartesian left-additive. Compatibility is expressed with
`IsAddMonHom` for the existing chosen projections, not with a second product structure. -/
lemma CartesianLeftAdditive.ofAddMonoidObjects
    (hfst : ∀ X Y : C, IsAddMonHom (fst X Y))
    (hsnd : ∀ X Y : C, IsAddMonHom (snd X Y)) :
    letI := LeftAdditive.ofAddMonoidObjects (C := C)
    CartesianLeftAdditive C := by
  let := LeftAdditive.ofAddMonoidObjects (C := C)
  constructor
  · intro X Y
    let : IsAddMonHom (fst X Y) := hfst X Y
    exact additive_of_addMonHom _
  · intro X Y
    let : IsAddMonHom (snd X Y) := hsnd X Y
    exact additive_of_addMonHom _

/-- Rebuilding the canonical additive monoid object from the induced hom-set addition
recovers the original object monoid. -/
lemma LeftAdditive.ofAddMonoidObjects_object (X : C) :
    letI := LeftAdditive.ofAddMonoidObjects (C := C)
    CartesianLeftAdditive.addMonObj X = (inferInstance : AddMonObj X) := by
  let := LeftAdditive.ofAddMonoidObjects (C := C)
  apply AddMonObj.ext
  change lift (fst X X) (snd X X) ≫ σ[X] = σ[X]
  rw [lift_fst_snd, Category.id_comp]

end CategoryTheory
