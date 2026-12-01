/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Avocado
module

public import MathlibExt.AlgebraicTopology.ModelCategory.PushoutProductBrown

/-!
# Unit axioms for a supplied replacement of a cofibrant ordinary unit

In the braided closed pushout-product model-category setting, cofibrancy of the ordinary tensor
unit and of a supplied replacement source `Q`, together with a trivial fibration `q : Q ⟶ 𝟙_ C`,
proves both unit tensor conditions at cofibrant `X`. The constructors retain the supplied
object, map or initial-unit factorization.

An initial-unit factorization proves its middle object cofibrant; ordinary unit cofibrancy
remains a separate input to the unit-witness constructors. The companion
`MonoidalUnitReplacementComparison` supplies the different route from an already established
witness without ordinary-unit cofibrancy.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.MorphismProperty
open scoped MonoidalCategory

namespace HomotopicalAlgebra

section UnitMaps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The entire left unit comparison for the specified original map to the
unit, with the actual left unitor. -/
noncomputable def leftUnitReplacementMap {Q : C} (q : Q ⟶ 𝟙_ C) :
    tensorLeft Q ⟶ 𝟭 C :=
  (tensoringLeft C).map q ≫ (leftUnitorNatIso C).hom

/-- The entire right unit comparison uses the same original map to the
unit and the actual right unitor. -/
noncomputable def rightUnitReplacementMap {Q : C} (q : Q ⟶ 𝟙_ C) :
    tensorRight Q ⟶ 𝟭 C :=
  (tensoringRight C).map q ≫ (rightUnitorNatIso C).hom

@[simp]
theorem leftUnitReplacementMap_app {Q : C} (q : Q ⟶ 𝟙_ C) (X : C) :
    (leftUnitReplacementMap q).app X = (q ▷ X) ≫ (λ_ X).hom :=
  rfl

@[simp]
theorem rightUnitReplacementMap_app {Q : C} (q : Q ⟶ 𝟙_ C) (X : C) :
    (rightUnitReplacementMap q).app X = (X ◁ q) ≫ (ρ_ X).hom :=
  rfl

/-- Left unit comparison is natural in every original input morphism. -/
theorem leftUnitReplacementMap_naturality
    {Q X Y : C} (q : Q ⟶ 𝟙_ C) (f : X ⟶ Y) :
    (Q ◁ f) ≫ (q ▷ Y) ≫ (λ_ Y).hom =
      ((q ▷ X) ≫ (λ_ X).hom) ≫ f :=
  (leftUnitReplacementMap q).naturality f

/-- Right unit comparison is natural in every original input morphism. -/
theorem rightUnitReplacementMap_naturality
    {Q X Y : C} (q : Q ⟶ 𝟙_ C) (f : X ⟶ Y) :
    (f ▷ Q) ≫ (Y ◁ q) ≫ (ρ_ Y).hom =
      ((X ◁ q) ≫ (ρ_ X).hom) ≫ f :=
  (rightUnitReplacementMap q).naturality f

/-- A specified comparison over the same unit preserves the entire left
unit natural transformation, including every tensor and unitor map. -/
theorem leftUnitReplacementMap_comparison
    {Q Q' : C} (q : Q ⟶ 𝟙_ C) (q' : Q' ⟶ 𝟙_ C)
    (a : Q ⟶ Q') (ha : a ≫ q' = q) :
    (tensoringLeft C).map a ≫ leftUnitReplacementMap q' =
      leftUnitReplacementMap q := by
  ext X
  change (a ▷ X) ≫ (q' ▷ X) ≫ (λ_ X).hom = (q ▷ X) ≫ (λ_ X).hom
  rw [← Category.assoc, ← comp_whiskerRight, ha]

/-- The same specified comparison preserves the entire right unit map. -/
theorem rightUnitReplacementMap_comparison
    {Q Q' : C} (q : Q ⟶ 𝟙_ C) (q' : Q' ⟶ 𝟙_ C)
    (a : Q ⟶ Q') (ha : a ≫ q' = q) :
    (tensoringRight C).map a ≫ rightUnitReplacementMap q' =
      rightUnitReplacementMap q := by
  ext X
  change (X ◁ a) ≫ (X ◁ q') ≫ (ρ_ X).hom = (X ◁ q) ≫ (ρ_ X).hom
  rw [← Category.assoc, ← whiskerLeft_comp, ha]

end UnitMaps

namespace MonoidalPushoutProductAxiom

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
variable (hPP : MonoidalPushoutProductAxiom C)
include hPP

/-- In the braided closed pushout-product model-category setting, a cofibrant ordinary unit,
cofibrant `Q`, trivial fibration `q : Q ⟶ 𝟙_ C`, and cofibrant `X` make `q ▷ X` weak. -/
theorem unitReplacement_whiskerRight_weak
    [IsCofibrant (𝟙_ C)] {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q)
    (hq : trivialFibrations C q) (X : C) [IsCofibrant X] :
    weakEquivalences C (q ▷ X) :=
  hPP.whiskerRight_mem_weakEquivalences q X inferInstance hQ inferInstance hq.2

/-- In the braided closed pushout-product model-category setting, a cofibrant ordinary unit,
cofibrant `Q`, trivial fibration `q : Q ⟶ 𝟙_ C`, and cofibrant `X` make `X ◁ q` weak. -/
theorem unitReplacement_whiskerLeft_weak
    [IsCofibrant (𝟙_ C)] {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q)
    (hq : trivialFibrations C q) (X : C) [IsCofibrant X] :
    weakEquivalences C (X ◁ q) :=
  hPP.whiskerLeft_mem_weakEquivalences X inferInstance q hQ inferInstance hq.2

/-- In the braided closed pushout-product model-category setting, a cofibrant ordinary unit,
cofibrant `Q`, trivial fibration `q : Q ⟶ 𝟙_ C`, and cofibrant `X` make the composite `(q ▷
X) ≫ (λ_ X).hom` weak. -/
theorem leftUnitReplacementMap_weak
    [IsCofibrant (𝟙_ C)] {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q)
    (hq : trivialFibrations C q) (X : C) [IsCofibrant X] :
    weakEquivalences C ((leftUnitReplacementMap q).app X) := by
  let _ : WeakEquivalence (q ▷ X) :=
    (weakEquivalence_iff _).mpr (hPP.unitReplacement_whiskerRight_weak q hQ hq X)
  rw [leftUnitReplacementMap_app]
  exact mem_weakEquivalences _

/-- In the braided closed pushout-product model-category setting, a cofibrant ordinary unit,
cofibrant `Q`, trivial fibration `q : Q ⟶ 𝟙_ C`, and cofibrant `X` make the composite `(X ◁
q) ≫ (ρ_ X).hom` weak. -/
theorem rightUnitReplacementMap_weak
    [IsCofibrant (𝟙_ C)] {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q)
    (hq : trivialFibrations C q) (X : C) [IsCofibrant X] :
    weakEquivalences C ((rightUnitReplacementMap q).app X) := by
  let _ : WeakEquivalence (X ◁ q) :=
    (weakEquivalence_iff _).mpr (hPP.unitReplacement_whiskerLeft_weak q hQ hq X)
  rw [rightUnitReplacementMap_app]
  exact mem_weakEquivalences _

/-- In the braided closed pushout-product model-category setting with cofibrant ordinary unit, a
given cofibrant `Q` and trivial fibration `q : Q ⟶ 𝟙_ C` give a unit witness retaining
exactly `Q,q` and the unit tensor condition for every cofibrant `X`. -/
noncomputable def unitAxiomWitnessOfCofibrantUnit
    [IsCofibrant (𝟙_ C)] {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q)
    (hq : trivialFibrations C q) : MonoidalUnitAxiomWitness C where
  Q := Q
  q := q
  Q_cofibrant := hQ
  q_trivialFibration := hq
  tensor_weak X hX := by
    let _ : IsCofibrant X := hX
    exact hPP.unitReplacement_whiskerRight_weak q hQ hq X

@[simp]
theorem unitAxiomWitnessOfCofibrantUnit_Q
    [IsCofibrant (𝟙_ C)] {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q)
    (hq : trivialFibrations C q) :
    (hPP.unitAxiomWitnessOfCofibrantUnit q hQ hq).Q = Q :=
  rfl

@[simp]
theorem unitAxiomWitnessOfCofibrantUnit_q
    [IsCofibrant (𝟙_ C)] {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q)
    (hq : trivialFibrations C q) :
    (hPP.unitAxiomWitnessOfCofibrantUnit q hQ hq).q = q :=
  rfl

omit hPP [BraidedCategory C] [MonoidalClosed C] in
/-- A supplied factorization of the initial-to-unit map into a cofibration and trivial fibration
proves its middle object `d.Z` cofibrant. This conclusion does not assert cofibrancy of the
ordinary tensor unit. -/
theorem isCofibrant_unitFactor
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) : IsCofibrant d.Z := by
  exact (isCofibrant_iff_of_isInitial d.i initialIsInitial).mpr
    ((cofibration_iff _).mpr d.hi)

/-- In the braided closed pushout-product setting with separately assumed cofibrant ordinary
unit, a supplied initial-unit cofibration/trivial-fibration factorization gives a witness
with `Q = d.Z` and `q = d.p`. -/
noncomputable def unitAxiomWitnessOfUnitFactor
    [IsCofibrant (𝟙_ C)]
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) : MonoidalUnitAxiomWitness C :=
  hPP.unitAxiomWitnessOfCofibrantUnit d.p (isCofibrant_unitFactor d) d.hp

@[simp]
theorem unitAxiomWitnessOfUnitFactor_Q
    [IsCofibrant (𝟙_ C)]
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) :
    (hPP.unitAxiomWitnessOfUnitFactor d).Q = d.Z :=
  rfl

@[simp]
theorem unitAxiomWitnessOfUnitFactor_q
    [IsCofibrant (𝟙_ C)]
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) :
    (hPP.unitAxiomWitnessOfUnitFactor d).q = d.p :=
  rfl

/-- Under the braided closed pushout-product laws and separately assumed ordinary-unit
cofibrancy, the witness from the supplied initial-unit factor retains its original factor
equation. -/
theorem unitAxiomWitnessOfUnitFactor_fac
    [IsCofibrant (𝟙_ C)]
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) :
    d.i ≫ (hPP.unitAxiomWitnessOfUnitFactor d).q = initial.to (𝟙_ C) :=
  d.fac

omit [BraidedCategory C] in
/-- For the selected closed symmetric monoidal structures, the given three pushout-product laws,
cofibrant ordinary unit and supplied initial-unit factorization give the model axiom record.
The unit-axiom nonemptiness is witnessed by that factor's middle object and right leg. -/
theorem monoidalModelOfUnitFactor
    [SymmetricCategory C] [IsCofibrant (𝟙_ C)]
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) :
    IsClosedSymmetricMonoidalModelCategory C where
  cofibration_pushoutProduct := hPP.cofibration_pushoutProduct
  trivial_pushoutProduct_left := hPP.trivial_pushoutProduct_left
  trivial_pushoutProduct_right := hPP.trivial_pushoutProduct_right
  unit_axiom := ⟨hPP.unitAxiomWitnessOfUnitFactor d⟩

/-- In the braided closed pushout-product setting with separately assumed cofibrant ordinary
unit, a supplied cofibration/trivial-fibration functorial factorization gives the unit
witness at its actual initial-unit middle object and right map. -/
noncomputable def unitAxiomWitnessOfFunctorialFactorization
    [IsCofibrant (𝟙_ C)]
    (F : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)) :
    MonoidalUnitAxiomWitness C :=
  hPP.unitAxiomWitnessOfUnitFactor (F.factorizationData (initial.to (𝟙_ C)))

@[simp]
theorem unitAxiomWitnessOfFunctorialFactorization_Q
    [IsCofibrant (𝟙_ C)]
    (F : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)) :
    (hPP.unitAxiomWitnessOfFunctorialFactorization F).Q =
      F.Z.obj (Arrow.mk (initial.to (𝟙_ C))) :=
  rfl

@[simp]
theorem unitAxiomWitnessOfFunctorialFactorization_q
    [IsCofibrant (𝟙_ C)]
    (F : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)) :
    (hPP.unitAxiomWitnessOfFunctorialFactorization F).q =
      F.p.app (Arrow.mk (initial.to (𝟙_ C))) :=
  rfl

end MonoidalPushoutProductAxiom

end HomotopicalAlgebra
