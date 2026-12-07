/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Homotopy.SBI
public import Mathlib.CategoryTheory.Quotient

/-!
# The category of mixed-homotopy classes

Existence of a B-compatible chain homotopy is a congruence on mixed maps.
The native categorical quotient therefore has precisely the mixed-homotopy
classes as its morphisms.

The ordinary homotopy category, the actual Connes homotopy category and the
native SBI diagram all factor through this quotient using the constructed
homotopies. The categorical quotient and its lifting theorem are reused.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace MixedComplex

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Two mixed maps are related when they admit an actual mixed homotopy. -/
def homotopyRel : HomRel (MixedComplex C) :=
  fun _ _ f g => Nonempty (MixedComplex.Homotopy f g)

/-- Symmetry, transitivity and whiskering make mixed homotopy a congruence. -/
instance homotopyRel_congruence : CategoryTheory.Congruence (homotopyRel C) where
  comp_left a := by
    rintro ⟨h⟩
    exact ⟨h.compLeft a⟩
  comp_right a := by
    rintro ⟨h⟩
    exact ⟨h.compRight a⟩
  equivalence :=
    ⟨fun f => ⟨MixedComplex.Homotopy.refl f⟩,
      fun _ _ ⟨h⟩ => ⟨h.symm⟩,
      fun _ _ _ ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩⟩

/-- The native quotient category of mixed complexes by mixed homotopies. -/
abbrev HomotopyCategory := CategoryTheory.Quotient (homotopyRel C)

/-- The canonical quotient retains every original mixed map. -/
abbrev homotopyQuotient : MixedComplex C ⥤ HomotopyCategory C :=
  CategoryTheory.Quotient.functor (homotopyRel C)

/-- Equality of quotient maps is equivalent to existence of the original
B-compatible homotopy, by the earned congruence. -/
theorem homotopyQuotient_map_eq_iff {M N : MixedComplex C} (f g : M ⟶ N) :
    (homotopyQuotient C).map f = (homotopyQuotient C).map g ↔
      Nonempty (MixedComplex.Homotopy f g) :=
  CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel C) f g

/-- The underlying native chain-homotopy category is a functor on mixed classes. -/
def underlyingHomotopyFunctor :
    HomotopyCategory C ⥤ _root_.HomotopyCategory C (ComplexShape.down ℕ) :=
  CategoryTheory.Quotient.lift (homotopyRel C)
    (MixedComplex.underlyingFunctor C ⋙
      _root_.HomotopyCategory.quotient C (ComplexShape.down ℕ))
    (by
      rintro M N f g ⟨h⟩
      exact _root_.HomotopyCategory.eq_of_homotopy _ _ h.underlying)

/-- A mixed equivalence gives an actual isomorphism of mixed-homotopy classes. -/
def homotopyQuotientIso {M N : MixedComplex C} (e : MixedComplex.HomotopyEquiv M N) :
    (homotopyQuotient C).obj M ≅ (homotopyQuotient C).obj N where
  hom := (homotopyQuotient C).map e.hom
  inv := (homotopyQuotient C).map e.inv
  hom_inv_id := by
    rw [← (homotopyQuotient C).map_comp]
    exact (CategoryTheory.Quotient.sound (homotopyRel C)
      ⟨e.homotopyHomInvId⟩).trans ((homotopyQuotient C).map_id M)
  inv_hom_id := by
    rw [← (homotopyQuotient C).map_comp]
    exact (CategoryTheory.Quotient.sound (homotopyRel C)
      ⟨e.homotopyInvHomId⟩).trans ((homotopyQuotient C).map_id N)

end MixedComplex

namespace MixedComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The actual Connes-total maps descend to the native homotopy category. -/
def connesHomotopyFunctor :
    HomotopyCategory C ⥤ _root_.HomotopyCategory C (ComplexShape.down ℕ) :=
  CategoryTheory.Quotient.lift (homotopyRel C)
    (connesTotalFunctor (C := C) ⋙
      _root_.HomotopyCategory.quotient C (ComplexShape.down ℕ))
    (by
      rintro M N f g ⟨h⟩
      exact _root_.HomotopyCategory.eq_of_homotopy _ _ h.connesTotal)

/-- The native SBI diagram depends only on the mixed-homotopy class. -/
def sbiHomotopyFunctor : HomotopyCategory C ⥤ NatSBIDiagram (A := C) :=
  CategoryTheory.Quotient.lift (homotopyRel C) (connesSBIDiagramFunctor (C := C))
    (by
      rintro M N f g ⟨h⟩
      exact h.sbiMap_eq)

/-- The descended SBI functor retains the two actual homology-map families. -/
theorem sbiHomotopyFunctor_map_quotient {M N : MixedComplex C} (f : M ⟶ N) :
    (sbiHomotopyFunctor C).map ((homotopyQuotient C).map f) =
      (connesSBIDiagramFunctor (C := C)).map f :=
  rfl

/-- The descended Connes functor retains the actual Connes chain map in its
native homotopy class. -/
theorem connesHomotopyFunctor_map_quotient {M N : MixedComplex C} (f : M ⟶ N) :
    (connesHomotopyFunctor C).map ((homotopyQuotient C).map f) =
      (_root_.HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
        ((connesTotalFunctor (C := C)).map f) :=
  rfl

end MixedComplex
