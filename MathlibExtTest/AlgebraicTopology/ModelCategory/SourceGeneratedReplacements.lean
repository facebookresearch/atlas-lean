/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedReplacementComparisons
public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementChoiceLocalization
public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedFunctorCoherence
public import MathlibExt.AlgebraicTopology.ModelCategory.QuillenDerivedAdjunction

/-!
# Clients of generated replacements and their derived comparisons

These clients start with generating families at the supplied regular cardinals.
They use the resulting factor maps, replacement functors, localization comparisons,
and derived functors together. The legacy replacement constructors remain usable.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe wC wD wE uC vC uD vD uE vE

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open CategoryTheory.Functor
open HomotopicalAlgebra.GeneratedFunctorialReplacements
open HomotopicalAlgebra.DerivedFunctorCoherence

namespace HomotopicalAlgebra.SourceGeneratedReplacementsClients

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {κC : Cardinal.{wC}} [Fact κC.IsRegular] [OrderBot κC.ord.ToType]
  (d e k : CofibrantGenerationData C κC)

example : CofibrantReplacementData (C := C) :=
  CofibrantReplacementData.fromGeneration d

example : FibrantReplacementData (C := C) :=
  FibrantReplacementData.fromGeneration d

/-- The two generated replacement maps still factor the entire initial and terminal maps. -/
theorem generatedFactors :
    (fromGeneration d).qInitial ≫ (fromGeneration d).q = initialMap (C := C) ∧
      (fromGeneration d).r ≫ (fromGeneration d).rTerminal = terminalMap (C := C) :=
  ⟨(fromGeneration d).q_fac, (fromGeneration d).r_fac⟩

/-- Both actual replacement functors preserve every weak arrow of the original model. -/
theorem generatedWeakMaps {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C f) :
    weakEquivalences C ((fromGeneration d).Q.map f) ∧
      weakEquivalences C ((fromGeneration d).R.map f) :=
  ⟨(fromGeneration d).q_map_weak f hf, (fromGeneration d).r_map_weak f hf⟩

/-- The same original arrow acts naturally on both generated weak comparison maps. -/
theorem generatedNaturalMaps {X Y : C} (f : X ⟶ Y) :
    (fromGeneration d).Q.map f ≫ (fromGeneration d).q.app Y =
        (fromGeneration d).q.app X ≫ f ∧
      f ≫ (fromGeneration d).r.app Y =
        (fromGeneration d).r.app X ≫ (fromGeneration d).R.map f :=
  ⟨(fromGeneration d).q.naturality f, (fromGeneration d).r.naturality f⟩

/-- Actual generated Q choices satisfy the complete localized composition law. -/
theorem generatedQChoices :
    Data.qChoiceIso (fromGeneration d) (fromGeneration e) ≪≫
        Data.qChoiceIso (fromGeneration e) (fromGeneration k) =
      Data.qChoiceIso (fromGeneration d) (fromGeneration k) :=
  Data.qChoiceIso_trans _ _ _

/-- Actual generated R choices satisfy the same full localized composition law. -/
theorem generatedRChoices :
    Data.rChoiceIso (fromGeneration d) (fromGeneration e) ≪≫
        Data.rChoiceIso (fromGeneration e) (fromGeneration k) =
      Data.rChoiceIso (fromGeneration d) (fromGeneration k) :=
  Data.rChoiceIso_trans _ _ _

variable {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {κD : Cardinal.{wD}} [Fact κD.IsRegular] [OrderBot κD.ord.ToType]
  (dD : CofibrantGenerationData D κD)
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]

/-- The generated left derived functor retains the actual map of the actual Q restriction. -/
theorem generatedLeftMap {X Y : C} (f : X ⟶ Y) :
    (left adj (fromGeneration d)).map ((projection C).map f) =
      (projection D).map (L.map ((GeneratedFunctorialReplacements.Q d).map f)) :=
  left_map adj (fromGeneration d) f

/-- The generated right derived functor retains the actual map of the actual R restriction. -/
theorem generatedRightMap {X Y : D} (f : X ⟶ Y) :
    (right adj (fromGeneration dD)).map ((projection D).map f) =
      (projection C).map (R.map ((GeneratedFunctorialReplacements.R dD).map f)) :=
  right_map adj (fromGeneration dD) f

/-- The complete generated left comparison has its left-derived universal property. -/
theorem generatedLeftUniversal :
    (left adj (fromGeneration d)).IsLeftDerivedFunctor
      (leftComparison adj (fromGeneration d)) (weakEquivalences C) :=
  leftIsDerived adj (fromGeneration d)

/-- The complete generated right comparison has its right-derived universal property. -/
theorem generatedRightUniversal :
    (right adj (fromGeneration dD)).IsRightDerivedFunctor
      (rightComparison adj (fromGeneration dD)) (weakEquivalences D) :=
  rightIsDerived adj (fromGeneration dD)

example : QuillenDerivedAdjunctionData adj := quillenDerivedAdjunctionData adj

example : (quillenDerivedAdjunctionData adj).leftDerived ⊣
    (quillenDerivedAdjunctionData adj).rightDerived :=
  (quillenDerivedAdjunctionData adj).adjunction

/-- The source-unit comparison follows from the generated universal property. -/
theorem generatedLeftSourceUnit :
    (leftCompositionIso (Adjunction.id (C := C)) adj (fromGeneration d)
        (fromGeneration d)).hom =
      whiskerRight (leftIdentityIso (fromGeneration d)).hom (left adj (fromGeneration d)) ≫
        (Functor.leftUnitor (left adj (fromGeneration d))).hom :=
  left_unit_source adj (fromGeneration d)

variable {E : Type uE} [Category.{vE} E] [ModelCategory E]
  {κE : Cardinal.{wE}} [Fact κE.IsRegular] [OrderBot κE.ord.ToType]
  (dE : CofibrantGenerationData E κE)
  {M : D ⥤ E} {S : E ⥤ D} (adj₂ : M ⊣ S) [adj₂.IsQuillenAdjunction]

/-- A composable left pair uses the original intermediate generated counit. -/
theorem generatedLeftComposite (X : C) :
    (leftCompositionIso adj adj₂ (fromGeneration d) (fromGeneration dD)).hom.app
        ((projection C).obj X) =
      (projection E).map
        (M.map ((GeneratedFunctorialReplacements.counit dD).app
          (L.obj ((GeneratedFunctorialReplacements.Q d).obj X)))) :=
  leftCompositionIso_app adj adj₂ (fromGeneration d) (fromGeneration dD) X

/-- A composable right pair uses the original intermediate generated unit. -/
theorem generatedRightComposite (Y : E) :
    (rightCompositionIso adj adj₂ (fromGeneration dD) (fromGeneration dE)).hom.app
        ((projection E).obj Y) =
      (projection C).map
        (R.map ((GeneratedFunctorialReplacements.unit dD).app
          (S.obj ((GeneratedFunctorialReplacements.R dE).obj Y)))) :=
  rightCompositionIso_app adj adj₂ (fromGeneration dD) (fromGeneration dE) Y

end HomotopicalAlgebra.SourceGeneratedReplacementsClients
