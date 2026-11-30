/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.AlgebraicTopology.ModelCategory.MonoidalUnitReplacementComparison

/-!
# Point-set criteria for a derived monoidal tensor

The criteria keep the actual tensor, model and unit replacement. They
require tensor cofibrancy and weak-map preservation at cofibrant endpoints,
and separate weak replacement-unit maps on both tensor sides. These are
point-set source properties, not a monoidal structure on the homotopy
category. No symmetry or cofibrancy of the ordinary tensor unit is required.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory MorphismProperty

namespace HomotopicalAlgebra.DerivedTensorSource

variable (C : Type u) [Category.{v} C] [ModelCategory C] [MonoidalCategory C]

/-- An actual replacement unit with separate left and right tensor conditions. -/
structure WeakUnitWitness extends MonoidalUnitAxiomWitness C where
  /-- The same original arrow also gives the right replacement-unit condition. -/
  tensorLeft_weak : ∀ X : C, IsCofibrant X → weakEquivalences C (X ◁ q)

/-- Literal source properties of the original tensor and replacement unit. -/
class TensorCriteria where
  /-- The tensor of two cofibrant objects is cofibrant. -/
  tensor_cofibrant : ∀ X Y : C, IsCofibrant X → IsCofibrant Y → IsCofibrant (X ⊗ Y)
  /-- Left tensor by a cofibrant object preserves weak maps between cofibrant endpoints. -/
  left_weak : ∀ K : C, IsCofibrant K → ∀ {X Y : C} (f : X ⟶ Y),
    IsCofibrant X → IsCofibrant Y → weakEquivalences C f → weakEquivalences C (K ◁ f)
  /-- Right tensor has the corresponding cofibrant-endpoint property. -/
  right_weak : ∀ {X Y : C} (f : X ⟶ Y) (K : C), IsCofibrant K →
    IsCofibrant X → IsCofibrant Y → weakEquivalences C f → weakEquivalences C (f ▷ K)
  /-- The original chosen unit witness and both tensor directions. -/
  unitWitness : WeakUnitWitness C

namespace TensorCriteria

variable {C} (s : TensorCriteria C)
include s

/-- The source criterion supplies the actual tensor cofibrancy instance. -/
theorem isCofibrant_tensorObj (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    IsCofibrant (X ⊗ Y) := s.tensor_cofibrant X Y inferInstance inferInstance

/-- The original source map is weak after right tensor at the stated cofibrant endpoints. -/
theorem whiskerRight_weakEquivalence_of_cofibrant
    {X Y : C} (f : X ⟶ Y) (K : C)
    [IsCofibrant X] [IsCofibrant Y] [IsCofibrant K] [WeakEquivalence f] :
    WeakEquivalence (f ▷ K) :=
  (weakEquivalence_iff _).mpr
    (s.right_weak f K inferInstance inferInstance inferInstance WeakEquivalence.mem)

/-- The same literal source condition supplies the left tensor weak map. -/
theorem whiskerLeft_weakEquivalence_of_cofibrant
    (K : C) {X Y : C} (f : X ⟶ Y)
    [IsCofibrant K] [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    WeakEquivalence (K ◁ f) :=
  (weakEquivalence_iff _).mpr
    (s.left_weak K inferInstance f inferInstance inferInstance WeakEquivalence.mem)

end TensorCriteria

namespace WeakUnitWitness

variable {C} (s : TensorCriteria C) (w : WeakUnitWitness C)
  {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q) (hq : trivialFibrations C q)

/-- The same source witness verifies the exact chosen replacement on both tensor sides. -/
def withReplacement : WeakUnitWitness C where
  Q := Q
  q := q
  Q_cofibrant := hQ
  q_trivialFibration := hq
  tensor_weak X hX := by
    have ha := s.right_weak (w.toMonoidalUnitAxiomWitness.comparison q hQ) X hX
      hQ w.Q_cofibrant (w.toMonoidalUnitAxiomWitness.comparison_weak q hQ hq)
    rw [← w.toMonoidalUnitAxiomWitness.comparison_fac q hQ, comp_whiskerRight]
    exact (weakEquivalences C).comp_mem _ _ ha (w.tensor_weak X hX)
  tensorLeft_weak X hX := by
    have ha := s.left_weak X hX (w.toMonoidalUnitAxiomWitness.comparison q hQ)
      hQ w.Q_cofibrant (w.toMonoidalUnitAxiomWitness.comparison_weak q hQ hq)
    rw [← w.toMonoidalUnitAxiomWitness.comparison_fac q hQ, whiskerLeft_comp]
    exact (weakEquivalences C).comp_mem _ _ ha (w.tensorLeft_weak X hX)

/-- The supplied replacement object remains unchanged. -/
theorem withReplacement_Q : (withReplacement s w q hQ hq).Q = Q := rfl

/-- The supplied original replacement arrow remains unchanged. -/
theorem withReplacement_q : (withReplacement s w q hQ hq).q = q := rfl

end WeakUnitWitness

namespace TensorCriteria

variable {C} [SymmetricCategory C] [MonoidalClosed C]

/-- Actual pushout-product proofs and the original unit witness supply the source criteria. -/
@[instance_reducible]
def ofPushoutProduct (P : MonoidalPushoutProductAxiom C) (w : MonoidalUnitAxiomWitness C) :
    TensorCriteria C where
  tensor_cofibrant X Y hX hY := by
    let _ : IsCofibrant X := hX
    let _ : IsCofibrant Y := hY
    exact P.isCofibrant_tensorObj X Y
  left_weak K hK {X Y} f hX hY hf := P.whiskerLeft_mem_weakEquivalences K hK f hX hY hf
  right_weak {X Y} f K hK hX hY hf := P.whiskerRight_mem_weakEquivalences f K hK hX hY hf
  unitWitness :=
    { toMonoidalUnitAxiomWitness := w
      tensorLeft_weak := w.tensorLeft_weak }

end TensorCriteria

end HomotopicalAlgebra.DerivedTensorSource
