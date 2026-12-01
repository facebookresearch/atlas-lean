/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.AlgebraicTopology.ModelCategory.MonoidalUnitReplacementComparison

/-!
# Point-set criteria for a chosen derived monoidal tensor

`TensorCriteria` supplies binary tensor cofibrancy, left and right weak-map preservation between
cofibrant endpoints, and a chosen unit replacement with both tensor conditions at cofibrant
objects. It does not select the functorial replacement `Q,q` later supplied by `Data`. The
generic tensor construction needs neither symmetry, closedness nor an ordinary cofibrant unit.

`TensorCriteria.ofPushoutProduct` is a separate sufficient construction for a model category
with closed symmetric monoidal structures, from the actual pushout-product laws and a one-sided
unit witness.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory MorphismProperty

namespace HomotopicalAlgebra.DerivedTensorSource

variable (C : Type u) [Category.{v} C] [ModelCategory C] [MonoidalCategory C]

/-- A cofibrant replacement source and trivial fibration to the unit with both weak tensor
conditions at cofibrant objects. Its parent witness stores `q ▷ X`; this structure
separately adds `X ◁ q` without requiring braiding. -/
structure WeakUnitWitness extends MonoidalUnitAxiomWitness C where
  /-- The additional unit condition without a braiding hypothesis: `X ◁ q` is weak for every
cofibrant `X`. -/
  tensorLeft_weak : ∀ X : C, IsCofibrant X → weakEquivalences C (X ◁ q)

/-- Literal source properties of the original tensor and replacement unit. -/
class TensorCriteria where
  /-- The tensor of two cofibrant objects is cofibrant. -/
  tensor_cofibrant : ∀ X Y : C, IsCofibrant X → IsCofibrant Y → IsCofibrant (X ⊗ Y)
  /-- Left tensor by a cofibrant object preserves weak maps between cofibrant endpoints. -/
  left_weak : ∀ K : C, IsCofibrant K → ∀ {X Y : C} (f : X ⟶ Y),
    IsCofibrant X → IsCofibrant Y → weakEquivalences C f → weakEquivalences C (K ◁ f)
  /-- Right tensor by a cofibrant fixed factor preserves a weak input map between two cofibrant
endpoints. -/
  right_weak : ∀ {X Y : C} (f : X ⟶ Y) (K : C), IsCofibrant K →
    IsCofibrant X → IsCofibrant Y → weakEquivalences C f → weakEquivalences C (f ▷ K)
  /-- The original chosen unit witness and both tensor directions. -/
  unitWitness : WeakUnitWitness C

namespace TensorCriteria

variable {C} (s : TensorCriteria C)
include s

/-- The supplied `TensorCriteria.tensor_cofibrant` field gives cofibrancy of `X ⊗ Y` when both
inputs `X,Y` are cofibrant. -/
theorem isCofibrant_tensorObj (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    IsCofibrant (X ⊗ Y) := s.tensor_cofibrant X Y inferInstance inferInstance

/-- The supplied right weak-preservation criterion makes `f ▷ K` weak when `f` is weak, both its
source and target are cofibrant, and the fixed tensor factor `K` is cofibrant. -/
theorem whiskerRight_weakEquivalence_of_cofibrant
    {X Y : C} (f : X ⟶ Y) (K : C)
    [IsCofibrant X] [IsCofibrant Y] [IsCofibrant K] [WeakEquivalence f] :
    WeakEquivalence (f ▷ K) :=
  (weakEquivalence_iff _).mpr
    (s.right_weak f K inferInstance inferInstance inferInstance WeakEquivalence.mem)

/-- The supplied left weak-preservation criterion makes `K ◁ f` weak when `f` is weak, both its
source and target are cofibrant, and `K` is cofibrant. -/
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

/-- Given tensor criteria `s`, an established two-sided unit witness `w`, cofibrant `Q` and
trivial fibration `q : Q ⟶ 𝟙_ C`, transfer both unit conditions to exactly `Q,q` by the
lifting comparison and the criteria's weak preservation at cofibrant endpoints. -/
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

/-- For selected model and closed symmetric monoidal structures, actual pushout-product laws `P`
and a one-sided unit witness `w` give `TensorCriteria`. Closedness and symmetry are required
by this sufficient construction; braiding supplies `X ◁ w.q` for cofibrant `X`. These are
not additional hypotheses of the independent generic criteria route. -/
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
