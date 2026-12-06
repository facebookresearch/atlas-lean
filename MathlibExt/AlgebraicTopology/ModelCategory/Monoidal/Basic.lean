/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.MorphismProperty.PushoutProductConditions
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

/-!
# Closed symmetric monoidal model source axioms

The pushout-product axioms impose three map-class conditions on the tensor. The unit axiom
asserts nonemptiness of a cofibrant replacement witness whose stored tensor condition is
`weakEquivalences C (q ▷ X)` for cofibrant `X`. In a braided setting,
`MonoidalUnitAxiomWitness.tensorLeft_weak` supplies the other direction. This file does not
select a witness from that nonemptiness. The class is the symmetric case of Hovey’s
monoidal model-category axioms.

## References

* M. Hovey, *Model Categories*, Definition 4.2.6.
-/

@[expose] public section

set_option autoImplicit false

universe v u

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.MorphismProperty
open scoped MonoidalCategory

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C]

/-- The pushout-product laws for a selected model structure, with no unit
axiom or tensor-unit cofibrancy included. -/
structure MonoidalPushoutProductAxiom : Prop where
  /-- The pushout-product of two cofibrations is a cofibration. -/
  cofibration_pushoutProduct :
    PushoutProductLe (cofibrations C) (cofibrations C) (cofibrations C)
  /-- The pushout-product of a trivial cofibration on the left and a cofibration on the right is a
trivial cofibration. -/
  trivial_pushoutProduct_left :
    PushoutProductLe (trivialCofibrations C) (cofibrations C)
      (trivialCofibrations C)
  /-- The pushout-product of a cofibration on the left and a trivial cofibration on the right is a
trivial cofibration. -/
  trivial_pushoutProduct_right :
    PushoutProductLe (cofibrations C) (trivialCofibrations C)
      (trivialCofibrations C)


/-- For selected model and monoidal structures, a cofibrant source `Q` and trivial fibration `q
: Q ⟶ 𝟙_ C` with the one-sided condition `weakEquivalences C (q ▷ X)` for every cofibrant
`X`. The ordinary unit is not assumed cofibrant. In a braided category the companion theorem
`MonoidalUnitAxiomWitness.tensorLeft_weak` gives `X ◁ q`; without braiding,
`WeakUnitWitness` expressly stores that additional condition. -/
structure MonoidalUnitAxiomWitness where
  /-- The chosen cofibrant replacement of the tensor unit. -/
  Q : C
  /-- The replacement map to the tensor unit. -/
  q : Q ⟶ 𝟙_ C
  /-- The replacement object is cofibrant. -/
  Q_cofibrant : IsCofibrant Q
  /-- The replacement map is a trivial fibration. -/
  q_trivialFibration : trivialFibrations C q
  /-- The stored one-sided unit condition: `q ▷ X` is weak for cofibrant `X`. -/
  tensor_weak : ∀ (X : C), IsCofibrant X →
    weakEquivalences C (q ▷ X)

/-- The pushout-product and unit axioms for the already selected model and
closed symmetric monoidal structures. -/
class IsClosedSymmetricMonoidalModelCategory
    [SymmetricCategory C] [MonoidalClosed C] : Prop extends MonoidalPushoutProductAxiom C where
  /-- Nonemptiness of the one-sided unit-replacement witness; this does not select a witness or
assert cofibrancy of the ordinary tensor unit. -/
  unit_axiom : Nonempty (MonoidalUnitAxiomWitness C)

/-- For the selected closed symmetric monoidal structures, a cofibrant ordinary unit and all
three given pushout-product laws supply the model axioms. The ordinary law takes two
cofibrations; each trivial law takes a trivial cofibration and another cofibration. The unit
witness here has `Q = 𝟙_ C` and `q = 𝟙 (𝟙_ C)`. -/
theorem isClosedSymmetricMonoidalModelCategory_of_isCofibrant_tensorUnit
    [SymmetricCategory C] [MonoidalClosed C] [IsCofibrant (𝟙_ C)]
    (cofibration_pushoutProduct :
      ∀ {A B K L : C} (i : A ⟶ B) (j : K ⟶ L),
        cofibrations C i → cofibrations C j →
          cofibrations C ((Arrow.mk i □ Arrow.mk j).hom))
    (trivial_pushoutProduct_left :
      ∀ {A B K L : C} (i : A ⟶ B) (j : K ⟶ L),
        trivialCofibrations C i → cofibrations C j →
          trivialCofibrations C ((Arrow.mk i □ Arrow.mk j).hom))
    (trivial_pushoutProduct_right :
      ∀ {A B K L : C} (i : A ⟶ B) (j : K ⟶ L),
        cofibrations C i → trivialCofibrations C j →
          trivialCofibrations C ((Arrow.mk i □ Arrow.mk j).hom)) :
    IsClosedSymmetricMonoidalModelCategory C where
  cofibration_pushoutProduct := by
    unfold PushoutProductLe
    intro A B K L i j hi hj
    exact cofibration_pushoutProduct i j hi hj
  trivial_pushoutProduct_left := by
    unfold PushoutProductLe
    intro A B K L i j hi hj
    exact trivial_pushoutProduct_left i j hi hj
  trivial_pushoutProduct_right := by
    unfold PushoutProductLe
    intro A B K L i j hi hj
    exact trivial_pushoutProduct_right i j hi hj
  unit_axiom := ⟨{
    Q := 𝟙_ C
    q := 𝟙 (𝟙_ C)
    Q_cofibrant := inferInstance
    q_trivialFibration := mem_trivialFibrations (𝟙 (𝟙_ C))
    tensor_weak := by
      intro X _
      rw [id_whiskerRight]
      exact mem_weakEquivalences (𝟙 ((𝟙_ C) ⊗ X)) }⟩

end HomotopicalAlgebra
