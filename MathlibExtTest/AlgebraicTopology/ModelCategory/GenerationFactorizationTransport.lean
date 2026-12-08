/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated.Equivalence
import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated.Existence
import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedFunctorialReplacements
import MathlibExt.CategoryTheory.MorphismProperty.Factorization.FactorArrowComparisonsData
import MathlibExt.CategoryTheory.MorphismProperty.Factorization.GivenDataEquality

/-! The fixed-cardinal generators, native replacement factories, and Arrow comparisons
use the supplied maps, including after transport along an explicit equivalence. -/

set_option autoImplicit false

universe w vC vD uC uD

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  [ModelCategory D] {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (e : C ≌ D) (d : CofibrantGenerationData D κ)

section Generation

example (h : IsCardinalLocallyPresentable D κ) : HasCompatibleCofibrantGeneration.{w} D := by
  let _ : IsCombinatorialModelCategory.{w} D := ⟨κ, inferInstance, inferInstance, h, ⟨d⟩⟩
  exact HasCompatibleCofibrantGeneration.ofCombinatorial

open HasCompatibleCofibrantGeneration in
example [HasCompatibleCofibrantGeneration.{w} D] {a b : Arrow D} (φ : a ⟶ b) :
    letI : Fact (cardinal (M := D)).IsRegular := cardinal_regular
    letI : OrderBot (cardinal (M := D)).ord.ToType := orderBot
    letI := generatingCofibrations_eligible (M := D)
    letI := generatingTrivialCofibrations_eligible (M := D)
    (cofibrantFactorizationData (M := D)).Z.map φ =
        SmallObject.objMap (generatingCofibrations (M := D)) (cardinal (M := D)) φ ∧
      (fibrantFactorizationData (M := D)).Z.map φ =
        SmallObject.objMap (generatingTrivialCofibrations (M := D)) (cardinal (M := D)) φ :=
  ⟨rfl, rfl⟩

open CofibrantGenerationData.Equivalence in
example :
    letI : ModelCategory C := modelCategory e
    (generationData e d).I = d.I.strictMap e.inverse ∧
      (generationData e d).J = d.J.strictMap e.inverse :=
  ⟨generationData_I e d, generationData_J e d⟩

end Generation

section Replacements

example :
    (CofibrantReplacementData.initialFactory d.cofibrantFactorizationData).i ≫
        (CofibrantReplacementData.fromGeneration d).q =
      CofibrantReplacementData.initialMap :=
  (CofibrantReplacementData.initialFactory d.cofibrantFactorizationData).fac

example :
    (FibrantReplacementData.fromGeneration d).r ≫
        (FibrantReplacementData.terminalFactory d.fibrantFactorizationData).p =
      FibrantReplacementData.terminalMap :=
  (FibrantReplacementData.terminalFactory d.fibrantFactorizationData).fac

-- The comparison squares below evaluate at the initial and terminal arrows of the
-- *transported* model. These are not replaced by freshly chosen target initial/terminal arrows.
open CofibrantGenerationData.Equivalence in
example (X : C) :
    letI : ModelCategory C := modelCategory e
    (cofibrantReplacementData e d).q.app X =
        ((cofibrantFactorizationData e d).originalFactorComparison.app
          (Arrow.mk (initial.to X))).right ∧
      (fibrantReplacementData e d).r.app X =
        ((fibrantFactorizationData e d).originalFactorComparison.app
          (Arrow.mk (terminal.from X))).left :=
  ⟨rfl, rfl⟩

open CofibrantGenerationData.Equivalence in
example {X Y : C} (f : X ⟶ Y) :
    letI : ModelCategory C := modelCategory e
    (cofibrantReplacementData e d).Q.map f =
        e.inverse.map (d.cofibrantFactorizationData.Z.map (e.functor.mapArrow.map
          (Arrow.homMk (𝟙 (⊥_ C)) f (CofibrantReplacementData.initialMap.naturality f)))) ∧
      (fibrantReplacementData e d).R.map f =
        e.inverse.map (d.fibrantFactorizationData.Z.map (e.functor.mapArrow.map
          (Arrow.homMk f (𝟙 (⊤_ C)) (FibrantReplacementData.terminalMap.naturality f)))) :=
  ⟨cofibrantReplacementData_Q_map e d f, fibrantReplacementData_R_map e d f⟩

end Replacements

section ArrowComparisons

open CofibrantGenerationData.Equivalence in
example (a : Arrow C) :
    let factor := cofibrantFactorizationData e d
    let compare := (factor.originalLeftFactorProjection ≫ factor.originalRightFactorInclusion).app a
    compare.left = e.unitIso.hom.app a.left ≫
        e.inverse.map (d.cofibrantFactorizationData.i.app (e.functor.mapArrow.obj a)) ∧
      compare.right = e.inverse.map
          (d.cofibrantFactorizationData.p.app (e.functor.mapArrow.obj a)) ≫
        e.unitIso.inv.app a.right := by
  dsimp only
  rw [originalLeftFactorProjection_comp_originalRightFactorInclusion]
  exact ⟨rfl, rfl⟩

open CofibrantGenerationData.Equivalence in
example {a b : Arrow C} (φ : a ⟶ b) :
    let factor := fibrantFactorizationData e d
    let compare := factor.originalLeftFactorProjection ≫ factor.originalRightFactorInclusion
    factor.originalLeftFactorFunctor.map φ ≫ compare.app b =
      compare.app a ≫ factor.originalRightFactorFunctor.map φ :=
  ( (fibrantFactorizationData e d).originalLeftFactorProjection ≫
    (fibrantFactorizationData e d).originalRightFactorInclusion).naturality φ

open CofibrantGenerationData.Equivalence in
example (a : Arrow C) :
    let source := cofibrantFactorizationData e d
    let target := d.cofibrantFactorizationData
    let mapped := e.functor.mapArrow.obj a
    let middle := e.counitIso.hom.app (target.Z.obj mapped)
    let leftSquare : e.functor.mapArrow.obj (source.originalLeftFactorFunctor.obj a) ⟶
        target.originalLeftFactorFunctor.obj mapped :=
      Arrow.homMk (𝟙 _) middle (by
        change 𝟙 _ ≫ target.i.app mapped = e.functor.map (source.i.app a) ≫ middle
        rw [Category.id_comp]
        exact (cofibrant_mapped_i e d a).symm)
    let rightSquare : e.functor.mapArrow.obj (source.originalRightFactorFunctor.obj a) ⟶
        target.originalRightFactorFunctor.obj mapped :=
      Arrow.homMk middle (𝟙 _) (by
        change middle ≫ target.p.app mapped = e.functor.map (source.p.app a) ≫ 𝟙 _
        rw [Category.comp_id]
        exact cofibrant_mapped_p e d a)
    e.functor.mapArrow.map (source.originalFactorComparison.app a) ≫ rightSquare =
      leftSquare ≫ target.originalFactorComparison.app mapped := by
  dsimp only
  apply Arrow.hom_ext
  · exact (cofibrant_mapped_i e d a).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (cofibrant_mapped_p e d a).symm

open CofibrantGenerationData.Equivalence in
example :
    let factor := cofibrantFactorizationData e d
    let reclassified := factor.ofLE le_rfl le_rfl
    reclassified = factor := by
  dsimp only
  exact eq_of_middle_and_heq_natural_maps _ _ rfl HEq.rfl HEq.rfl

end ArrowComparisons
