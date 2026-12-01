/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Avocado
module

public import MathlibExt.AlgebraicTopology.ModelCategory.MonoidalUnitFromPushoutProduct

/-!
# Comparing an established unit witness with a supplied replacement

An explicit existing witness `w` and a map `q : Q ⟶ 𝟙_ C` with cofibrant domain give a lifting
comparison into `w.Q`. The comparison is weak when `q` is a trivial fibration. In the braided
closed pushout-product setting, Brown preservation between these cofibrant replacement sources
transports the established unit conditions to `q` at each cofibrant tensor factor.

This route retains the supplied source and map and requires an existing witness, rather than
cofibrancy of the ordinary unit or a selection from the unit axiom's nonemptiness.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory BraidedCategory
open CategoryTheory.MorphismProperty
open scoped MonoidalCategory

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C] [MonoidalCategory C]

namespace MonoidalUnitAxiomWitness

/-- An established one-sided unit witness `w` and any map `q : Q ⟶ 𝟙_ C` with cofibrant domain
give a lift `Q ⟶ w.Q` over the unit, using the trivial fibration `w.q`. No weak-equivalence
hypothesis on `q` is needed to construct the lift. -/
noncomputable def comparison (w : MonoidalUnitAxiomWitness C)
    {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q) : Q ⟶ w.Q := by
  let _ : Cofibration (initial.to Q) := hQ
  let _ : Fibration w.q := ((mem_trivialFibrations_iff (f := w.q)).mp w.q_trivialFibration).1
  let _ : WeakEquivalence w.q :=
    ((mem_trivialFibrations_iff (f := w.q)).mp w.q_trivialFibration).2
  let sq : CommSq (initial.to w.Q) (initial.to Q) w.q q :=
    ⟨initialIsInitial.hom_ext _ _⟩
  exact sq.lift

/-- For an established witness `w` and any unit map `q` with cofibrant domain, the chosen lift
satisfies `w.comparison q hQ ≫ w.q = q`; constructing this factor equation does not require
`q` weak. -/
@[reassoc]
theorem comparison_fac (w : MonoidalUnitAxiomWitness C)
    {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q) :
    w.comparison q hQ ≫ w.q = q := by
  let _ : Cofibration (initial.to Q) := hQ
  let _ : Fibration w.q := ((mem_trivialFibrations_iff (f := w.q)).mp w.q_trivialFibration).1
  let _ : WeakEquivalence w.q :=
    ((mem_trivialFibrations_iff (f := w.q)).mp w.q_trivialFibration).2
  let sq : CommSq (initial.to w.Q) (initial.to Q) w.q q :=
    ⟨initialIsInitial.hom_ext _ _⟩
  exact sq.fac_right

/-- For an established unit witness `w`, cofibrant `Q` and trivial fibration `q : Q ⟶ 𝟙_ C`, the
comparison `Q ⟶ w.Q` is weak by its factor equation and two-out-of-three. The trivial-
fibration hypothesis on `q` is required. -/
theorem comparison_weak (w : MonoidalUnitAxiomWitness C)
    {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q)
    (hq : trivialFibrations C q) : weakEquivalences C (w.comparison q hQ) := by
  apply (weakEquivalences C).of_postcomp (w.comparison q hQ) w.q w.q_trivialFibration.2
  rw [w.comparison_fac]
  exact hq.2

/-- In a braided monoidal model-category setting, an established witness `w` gives
`weakEquivalences C (X ◁ w.q)` for cofibrant `X` from its stored condition on `w.q ▷ X`,
through the whole-arrow braiding isomorphism. -/
theorem tensorLeft_weak [BraidedCategory C] (w : MonoidalUnitAxiomWitness C)
    (X : C) (hX : IsCofibrant X) : weakEquivalences C (X ◁ w.q) := by
  let e : Arrow.mk (w.q ▷ X) ≅ Arrow.mk (X ◁ w.q) :=
    Arrow.isoMk (β_ w.Q X) (β_ (𝟙_ C) X) (braiding_naturality_left w.q X).symm
  exact ((weakEquivalences C).arrow_mk_iso_iff e).mp (w.tensor_weak X hX)

end MonoidalUnitAxiomWitness

namespace MonoidalPushoutProductAxiom

variable [BraidedCategory C] [MonoidalClosed C]
variable (hPP : MonoidalPushoutProductAxiom C)
include hPP

/-- In the braided closed pushout-product setting, an established unit witness `w`, cofibrant
`Q`, trivial fibration `q : Q ⟶ 𝟙_ C`, and cofibrant tensor factor `X` make `w.comparison q
hQ ▷ X` weak. Ordinary-unit cofibrancy is not assumed. -/
theorem unitWitness_comparison_whiskerRight_weak
    (w : MonoidalUnitAxiomWitness C) {Q : C} (q : Q ⟶ 𝟙_ C)
    (hQ : IsCofibrant Q) (hq : trivialFibrations C q)
    (X : C) (hX : IsCofibrant X) :
    weakEquivalences C (w.comparison q hQ ▷ X) :=
  hPP.whiskerRight_mem_weakEquivalences (w.comparison q hQ) X hX hQ w.Q_cofibrant
    (w.comparison_weak q hQ hq)

/-- In the braided closed pushout-product setting, an established unit witness `w`, cofibrant
`Q`, trivial fibration `q : Q ⟶ 𝟙_ C`, and cofibrant tensor factor `X` make `X ◁
w.comparison q hQ` weak. Ordinary-unit cofibrancy is not assumed. -/
theorem unitWitness_comparison_whiskerLeft_weak
    (w : MonoidalUnitAxiomWitness C) {Q : C} (q : Q ⟶ 𝟙_ C)
    (hQ : IsCofibrant Q) (hq : trivialFibrations C q)
    (X : C) (hX : IsCofibrant X) :
    weakEquivalences C (X ◁ w.comparison q hQ) :=
  hPP.whiskerLeft_mem_weakEquivalences X hX (w.comparison q hQ) hQ w.Q_cofibrant
    (w.comparison_weak q hQ hq)

/-- In the braided closed pushout-product setting, an established unit witness `w`, cofibrant
`Q`, trivial fibration `q : Q ⟶ 𝟙_ C`, and cofibrant tensor factor `X` make `q ▷ X` weak.
Ordinary-unit cofibrancy is not assumed. -/
theorem unitReplacement_whiskerRight_weak_of_witness
    (w : MonoidalUnitAxiomWitness C) {Q : C} (q : Q ⟶ 𝟙_ C)
    (hQ : IsCofibrant Q) (hq : trivialFibrations C q)
    (X : C) (hX : IsCofibrant X) : weakEquivalences C (q ▷ X) := by
  rw [← w.comparison_fac q hQ, comp_whiskerRight]
  exact (weakEquivalences C).comp_mem _ _
    (hPP.unitWitness_comparison_whiskerRight_weak w q hQ hq X hX) (w.tensor_weak X hX)

/-- In the braided closed pushout-product setting, an established unit witness `w`, cofibrant
`Q`, trivial fibration `q : Q ⟶ 𝟙_ C`, and cofibrant tensor factor `X` make `X ◁ q` weak.
Ordinary-unit cofibrancy is not assumed. -/
theorem unitReplacement_whiskerLeft_weak_of_witness
    (w : MonoidalUnitAxiomWitness C) {Q : C} (q : Q ⟶ 𝟙_ C)
    (hQ : IsCofibrant Q) (hq : trivialFibrations C q)
    (X : C) (hX : IsCofibrant X) : weakEquivalences C (X ◁ q) := by
  rw [← w.comparison_fac q hQ, whiskerLeft_comp]
  exact (weakEquivalences C).comp_mem _ _
    (hPP.unitWitness_comparison_whiskerLeft_weak w q hQ hq X hX) (w.tensorLeft_weak X hX)

/-- In the braided closed pushout-product setting, an established witness `w`, a supplied
cofibrant source `Q` and trivial fibration `q` to the unit give a new witness with exactly
`Q,q`. Its tensor condition is verified at cofibrant `X`; no ordinary-unit cofibrancy is
required. -/
noncomputable def unitAxiomWitnessOfReplacementAndWitness
    (w : MonoidalUnitAxiomWitness C) {Q : C} (q : Q ⟶ 𝟙_ C)
    (hQ : IsCofibrant Q) (hq : trivialFibrations C q) : MonoidalUnitAxiomWitness C where
  Q := Q
  q := q
  Q_cofibrant := hQ
  q_trivialFibration := hq
  tensor_weak X hX := hPP.unitReplacement_whiskerRight_weak_of_witness w q hQ hq X hX

/-- In the braided closed pushout-product setting, an established witness `w` and a supplied
cofibration/trivial-fibration factorization of the initial-unit map give a witness with
exactly the factor's middle object and right map, without assuming the ordinary unit
cofibrant. -/
noncomputable def unitAxiomWitnessOfUnitFactorAndWitness
    (w : MonoidalUnitAxiomWitness C)
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) : MonoidalUnitAxiomWitness C :=
  hPP.unitAxiomWitnessOfReplacementAndWitness w d.p (isCofibrant_unitFactor d) d.hp

@[simp]
theorem unitAxiomWitnessOfUnitFactorAndWitness_Q
    (w : MonoidalUnitAxiomWitness C)
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) :
    (hPP.unitAxiomWitnessOfUnitFactorAndWitness w d).Q = d.Z :=
  rfl

@[simp]
theorem unitAxiomWitnessOfUnitFactorAndWitness_q
    (w : MonoidalUnitAxiomWitness C)
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) :
    (hPP.unitAxiomWitnessOfUnitFactorAndWitness w d).q = d.p :=
  rfl

/-- In the braided closed pushout-product setting, the existing witness and supplied initial-
unit cofibration/trivial-fibration factor give the new witness's original factor equation.
Ordinary-unit cofibrancy is not required. -/
theorem unitAxiomWitnessOfUnitFactorAndWitness_fac
    (w : MonoidalUnitAxiomWitness C)
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) :
    d.i ≫ (hPP.unitAxiomWitnessOfUnitFactorAndWitness w d).q = initial.to (𝟙_ C) :=
  d.fac

end MonoidalPushoutProductAxiom

end HomotopicalAlgebra
