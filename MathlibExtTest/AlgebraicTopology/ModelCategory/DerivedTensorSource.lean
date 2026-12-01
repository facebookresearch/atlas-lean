/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceCoherence
import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedReplacementConstruction
import MathlibExt.CategoryTheory.Monoidal.PushoutProductInitial
import MathlibExt.AlgebraicTopology.ModelCategory.PushoutProductQuillen

/-!
# Generic derived tensor API probes

The generic examples use supplied replacement data together with the literal
tensor source criteria, without symmetry, closedness or unit cofibrancy.
The constructor clients separately build replacements from specified factories
and generation data, and build criteria through the closed symmetric PP/unit
route. Initial-map and right-tensor clients retain their own weaker settings.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v w₁ w₂

open CategoryTheory MonoidalCategory HomotopicalAlgebra
open HomotopicalAlgebra.DerivedTensorSource

section GenericCriteria

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C]

local notation "γ" => MorphismProperty.Q (weakEquivalences C)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)

example (d : GeneratedFunctorialReplacements.Data (C := C)) : MonoidalCategory Ho :=
  MonoidalHo.monoidalCategory d

example (d : GeneratedFunctorialReplacements.Data (C := C)) (X Y : C)
    [IsCofibrant X] [IsCofibrant Y] :
    ((tensor d).obj ((γ).obj X)).obj ((γ).obj Y) ≅ (γ).obj (X ⊗ Y) :=
  cofibrantComparison d X Y

example (d : GeneratedFunctorialReplacements.Data (C := C))
    {X Y : C} (f : X ⟶ Y) (K : C) :
    ((tensor d).map ((γ).map f)).app ((γ).obj K) ≫ (comparison d Y K).hom =
      (comparison d X K).hom ≫ (γ).map (d.Q.map f ▷ d.Q.obj K) :=
  comparison_naturality_left d f K

end GenericCriteria

namespace SpecifiedFactoryClients

open Limits MorphismProperty GeneratedFunctorialReplacements

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C))
  (Ff : FunctorialFactorizationData (trivialCofibrations C) (fibrations C))

-- These clients construct the data rather than assume an arbitrary Data.
-- Both complete maps are compared with the specified factory on its square.
example {X Y : C} (f : X ⟶ Y) :
    (replacementsOfFactors Fc Ff).Q.map f =
      Fc.Z.map (Arrow.homMk (𝟙 (⊥_ C)) f (by simp [initialMap])) :=
  replacementsOfFactors_Q_map Fc Ff f

example {X Y : C} (f : X ⟶ Y) :
    (replacementsOfFactors Fc Ff).R.map f =
      Ff.Z.map (Arrow.homMk f (𝟙 (⊤_ C)) (by simp [terminalMap])) :=
  replacementsOfFactors_R_map Fc Ff f

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (replacementsOfFactors Fc Ff).Q.map (f ≫ g) =
      Fc.Z.map (Arrow.homMk (f := Arrow.mk (initial.to X))
        (g := Arrow.mk (initial.to Y)) (𝟙 (⊥_ C)) f (by simp)) ≫
        Fc.Z.map (Arrow.homMk (f := Arrow.mk (initial.to Y))
          (g := Arrow.mk (initial.to Z)) (𝟙 (⊥_ C)) g (by simp)) := by
  rw [Functor.map_comp, replacementsOfFactors_Q_map, replacementsOfFactors_Q_map]
  rfl

end SpecifiedFactoryClients

namespace GeneratedComparisonClients

open Limits MorphismProperty GeneratedFunctorialReplacements

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ₁ : Cardinal.{w₁}} [Fact κ₁.IsRegular] [OrderBot κ₁.ord.ToType]
  {κ₂ : Cardinal.{w₂}} [Fact κ₂.IsRegular] [OrderBot κ₂.ord.ToType]
  (d : CofibrantGenerationData C κ₁) (e : CofibrantGenerationData C κ₂)

example {X Y : C} (f : X ⟶ Y) :
    (fromGeneration d).Q.map f =
        d.cofibrantFactorizationData.Z.map
          (Arrow.homMk (𝟙 (⊥_ C)) f (by simp [initialMap])) ∧
      (fromGeneration d).R.map f =
        d.fibrantFactorizationData.Z.map
          (Arrow.homMk f (𝟙 (⊤_ C)) (by simp [terminalMap])) := by
  constructor <;> rfl

-- The span center and each leg use the two actual generation choices.
example (X : C) :
    IsCofibrant (((fromGeneration d).Q ⋙ (fromGeneration e).Q).obj X) :=
  (fromGeneration e).q_cofibrant ((fromGeneration d).Q.obj X)

example (X : C) :
    (qComparisonLeft d e).app X = (fromGeneration e).q.app ((fromGeneration d).Q.obj X) ∧
      (qComparisonRight d e).app X = (fromGeneration e).Q.map ((fromGeneration d).q.app X) := by
  exact ⟨Q_comparison_left_app d e X, Q_comparison_right_app d e X⟩

example (X : C) :
    (qComparisonLeft d e).app X ≫ (fromGeneration d).q.app X =
      (qComparisonRight d e).app X ≫ (fromGeneration e).q.app X := by
  exact NatTrans.congr_app (Q_comparison_counits d e) X

-- The cospan center and its two incoming legs retain the same R choices.
example (X : C) :
    IsFibrant (((fromGeneration d).R ⋙ (fromGeneration e).R).obj X) :=
  (fromGeneration e).r_fibrant ((fromGeneration d).R.obj X)

example (X : C) :
    (rComparisonLeft d e).app X = (fromGeneration e).r.app ((fromGeneration d).R.obj X) ∧
      (rComparisonRight d e).app X = (fromGeneration e).R.map ((fromGeneration d).r.app X) := by
  exact ⟨R_comparison_left_app d e X, R_comparison_right_app d e X⟩

example (X : C) :
    (fromGeneration d).r.app X ≫ (rComparisonLeft d e).app X =
      (fromGeneration e).r.app X ≫ (rComparisonRight d e).app X := by
  exact NatTrans.congr_app (R_comparison_units d e) X

end GeneratedComparisonClients

namespace ExplicitUnitConstructorClients

open Limits MorphismProperty

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  (P : MonoidalPushoutProductAxiom C)

-- The existing-witness route imposes no cofibrancy on the ordinary unit.
-- The criteria retain the supplied replacement object and its original map,
-- and their tensor laws are checked on that map rather than a fresh choice.
example (w : MonoidalUnitAxiomWitness C) {U : C} (q : U ⟶ 𝟙_ C)
    (hU : IsCofibrant U) (hq : trivialFibrations C q) (X : C) [IsCofibrant X] :
    (TensorCriteria.ofPushoutProduct P
        (P.unitAxiomWitnessOfReplacementAndWitness w q hU hq)).unitWitness.Q = U ∧
      (TensorCriteria.ofPushoutProduct P
        (P.unitAxiomWitnessOfReplacementAndWitness w q hU hq)).unitWitness.q = q ∧
      weakEquivalences C (q ▷ X) ∧ weakEquivalences C (X ◁ q) := by
  let s := TensorCriteria.ofPushoutProduct P
    (P.unitAxiomWitnessOfReplacementAndWitness w q hU hq)
  exact ⟨rfl, rfl, s.unitWitness.tensor_weak X inferInstance,
    s.unitWitness.tensorLeft_weak X inferInstance⟩

example (w : MonoidalUnitAxiomWitness C)
    (t : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) (X : C) [IsCofibrant X] :
    (P.unitAxiomWitnessOfUnitFactorAndWitness w t).Q = t.Z ∧
      (P.unitAxiomWitnessOfUnitFactorAndWitness w t).q = t.p ∧
      t.i ≫ (P.unitAxiomWitnessOfUnitFactorAndWitness w t).q = initial.to (𝟙_ C) ∧
      weakEquivalences C (t.p ▷ X) := by
  exact ⟨P.unitAxiomWitnessOfUnitFactorAndWitness_Q w t,
    P.unitAxiomWitnessOfUnitFactorAndWitness_q w t,
    P.unitAxiomWitnessOfUnitFactorAndWitness_fac w t,
    (P.unitAxiomWitnessOfUnitFactorAndWitness w t).tensor_weak X inferInstance⟩

example (w : MonoidalUnitAxiomWitness C) {U : C} (q : U ⟶ 𝟙_ C)
    (hU : IsCofibrant U) (hq : trivialFibrations C q) (X : C) [IsCofibrant X] :
    (WeakUnitWitness.withReplacement (TensorCriteria.ofPushoutProduct P w)
      (TensorCriteria.ofPushoutProduct P w).unitWitness q hU hq).Q = U ∧
      (WeakUnitWitness.withReplacement (TensorCriteria.ofPushoutProduct P w)
        (TensorCriteria.ofPushoutProduct P w).unitWitness q hU hq).q = q ∧
      weakEquivalences C (X ◁ q) := by
  let s := TensorCriteria.ofPushoutProduct P w
  let v := WeakUnitWitness.withReplacement s s.unitWitness q hU hq
  exact ⟨WeakUnitWitness.withReplacement_Q s s.unitWitness q hU hq,
    WeakUnitWitness.withReplacement_q s s.unitWitness q hU hq,
    v.tensorLeft_weak X inferInstance⟩

-- This route constructs the FIRST witness, so ordinary unit cofibrancy is
-- supplied explicitly rather than inferred from the replacement factor.
example [IsCofibrant (𝟙_ C)] {U : C} (q : U ⟶ 𝟙_ C)
    (hU : IsCofibrant U) (hq : trivialFibrations C q) (X : C) [IsCofibrant X] :
    (P.unitAxiomWitnessOfCofibrantUnit q hU hq).Q = U ∧
      (P.unitAxiomWitnessOfCofibrantUnit q hU hq).q = q ∧
      weakEquivalences C (q ▷ X) := by
  exact ⟨P.unitAxiomWitnessOfCofibrantUnit_Q q hU hq,
    P.unitAxiomWitnessOfCofibrantUnit_q q hU hq,
    (P.unitAxiomWitnessOfCofibrantUnit q hU hq).tensor_weak X inferInstance⟩

example [IsCofibrant (𝟙_ C)]
    (t : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) :
    (P.unitAxiomWitnessOfUnitFactor t).Q = t.Z ∧
      (P.unitAxiomWitnessOfUnitFactor t).q = t.p ∧
      t.i ≫ (P.unitAxiomWitnessOfUnitFactor t).q = initial.to (𝟙_ C) := by
  exact ⟨P.unitAxiomWitnessOfUnitFactor_Q t, P.unitAxiomWitnessOfUnitFactor_q t,
    P.unitAxiomWitnessOfUnitFactor_fac t⟩

example [IsCofibrant (𝟙_ C)]
    (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)) :
    (P.unitAxiomWitnessOfFunctorialFactorization Fc).Q =
        Fc.Z.obj (Arrow.mk (initial.to (𝟙_ C))) ∧
      (P.unitAxiomWitnessOfFunctorialFactorization Fc).q =
        Fc.p.app (Arrow.mk (initial.to (𝟙_ C))) ∧
      Fc.i.app (Arrow.mk (initial.to (𝟙_ C))) ≫
          (P.unitAxiomWitnessOfFunctorialFactorization Fc).q = initial.to (𝟙_ C) := by
  refine ⟨P.unitAxiomWitnessOfFunctorialFactorization_Q Fc,
    P.unitAxiomWitnessOfFunctorialFactorization_q Fc, ?_⟩
  rw [P.unitAxiomWitnessOfFunctorialFactorization_q]
  exact Fc.fac_app

-- An end-to-end client supplies both factories and constructs TensorCriteria
-- from the supplied unit factor; no TensorCriteria outcome is assumed.
example [IsCofibrant (𝟙_ C)]
    (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C))
    (Ff : FunctorialFactorizationData (trivialCofibrations C) (fibrations C)) :
    MonoidalCategory (MorphismProperty.Localization (weakEquivalences C)) := by
  letI := TensorCriteria.ofPushoutProduct P (P.unitAxiomWitnessOfFunctorialFactorization Fc)
  exact MonoidalHo.monoidalCategory (GeneratedFunctorialReplacements.replacementsOfFactors Fc Ff)

end ExplicitUnitConstructorClients

namespace InitialTensorComparisonClients

open Limits
open CategoryTheory.MonoidalCategory.Arrow.PushoutProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]

-- Only the stated initial tensor objects are supplied: there is no
-- Cartesian structure in this constructor's context.
example (X : Arrow C) {I : C} (hI : IsInitial I) (K : C)
    (hA : IsInitial (I ⊗ X.left)) (hB : IsInitial (I ⊗ X.right))
    {Z : C} (f : K ⊗ X.right ⟶ Z) :
    (isInitialIsoOfTensor X hI (K := K) hA hB).hom.right ≫ f = f := by
  exact (congrArg (fun u : K ⊗ X.right ⟶ K ⊗ X.right => u ≫ f)
    (isInitialIsoOfTensor_hom_right X hI (K := K) hA hB)).trans (Category.id_comp f)

example (X : Arrow C) {I : C} (hI : IsInitial I) (K : C)
    (hA : IsInitial (I ⊗ X.left)) (hB : IsInitial (I ⊗ X.right)) :
    (isInitialIsoOfTensor X hI (K := K) hA hB).hom.left ≫ K ◁ X.hom =
      (Arrow.mk (hI.to K) □ X).hom := by
  exact (Arrow.w_mk_right (isInitialIsoOfTensor X hI (K := K) hA hB).hom).trans
    ((congrArg (fun u : K ⊗ X.right ⟶ K ⊗ X.right =>
        (Arrow.mk (hI.to K) □ X).hom ≫ u)
      (isInitialIsoOfTensor_hom_right X hI (K := K) hA hB)).trans (Category.comp_id _))

-- Closedness supplies left-tensor preservation for the RIGHT initial-map
-- comparison. Neither Cartesian structure nor braiding is assumed here.
example [MonoidalClosed C] (X : Arrow C) {I : C} (hI : IsInitial I) (K : C)
    {Z : C} (f : X.right ⊗ K ⟶ Z) :
    (isInitialRightIsoOfPreservesInitial X hI (K := K)).hom.right ≫ f = f := by
  exact (congrArg (fun u : X.right ⊗ K ⟶ X.right ⊗ K => u ≫ f)
    (isInitialRightIsoOfTensor_hom_right X hI (K := K)
      (IsInitial.isInitialObj (tensorLeft X.left) I hI)
      (IsInitial.isInitialObj (tensorLeft X.right) I hI))).trans (Category.id_comp f)

end InitialTensorComparisonClients

namespace RightTensorAdjunctionClients

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalClosed C]

-- Braiding is used in its actual orientation, without imposing symmetry.
-- Standard adjunction naturality checks composition with an arbitrary map.
example (K : C) {X Y Z : C} (f : X ⊗ K ⟶ Y) (g : Y ⟶ Z) :
    (tensorRightIhomAdjunction K).homEquiv X Z (f ≫ g) =
      MonoidalClosed.curry ((β_ K X).hom ≫ f) ≫ (ihom K).map g := by
  rw [(tensorRightIhomAdjunction K).homEquiv_naturality_right,
    tensorRightIhomAdjunction_homEquiv_apply]

example (K : C) {X Y Z : C} (f : X ⟶ (ihom K).obj Y) (g : Y ⟶ Z) :
    ((tensorRightIhomAdjunction K).homEquiv X Z).symm (f ≫ (ihom K).map g) =
      (β_ K X).inv ≫ MonoidalClosed.uncurry f ≫ g := by
  rw [(tensorRightIhomAdjunction K).homEquiv_naturality_right_symm,
    tensorRightIhomAdjunction_homEquiv_symm_apply]
  exact Category.assoc _ _ _

example (K : C) {Y Z : C} (f : Y ⟶ Z) :
    (tensorRightIhomAdjunction K).counit.app Y ≫ f =
      ((β_ K ((ihom K).obj Y)).inv ≫ (ihom.ev K).app Y) ≫ f := by
  rw [tensorRightIhomAdjunction_counit_app]

end RightTensorAdjunctionClients
