/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrationClassComparison
public import MathlibExt.AlgebraicTopology.ModelCategory.FunctorialFramings

/-!
# Original generation and arbitrary maps in the constructed framings

This client uses the selected generation data to construct every frame.
It checks the complete I/J factor records, transports arbitrary frame maps
through the original Q/R degree-zero isomorphisms, and constructs the two
whole augmentation squares. The boundary and weak maps are outputs of the
same source construction, with no framing or localized model supplied.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w

open CategoryTheory Limits MorphismProperty Simplicial
open HomotopicalAlgebra HomotopicalAlgebra.FunctorialFramings

variable {C : Type u} [Category.{v} C] [M₀ : ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)

-- The same original whole coefficient factories drive both normalized Reedy factors.
example :
    leftFactor d = ReedyStructure.DegreeFactorization.classifiedFactor
      SimplexCategory.reedy (leftEndpointArrow d)
      (fun {_ _} f ↦ FramingCoefficientFactory.cofibrant d.cofibrantFactorizationData f) ∧
    rightFactor d = ReedyStructure.DegreeFactorization.classifiedFactor
      SimplexCategory.reedyOp (rightEndpointArrow d)
      (fun {_ _} f ↦ FramingCoefficientFactory.fibrant d.fibrantFactorizationData f) :=
  ⟨rfl, rfl⟩

-- Both full factor equations hold at every original coefficient and every degree.
example (X : C) (n : SimplexCategory) :
    ((leftFactor d).i.app n).app X ≫ ((leftFactor d).p.app n).app X =
        ((leftEndpointArrow d).app n).app X ∧
      ((rightFactor d).i.app (.op n)).app X ≫ ((rightFactor d).p.app (.op n)).app X =
        ((rightEndpointArrow d).app (.op n)).app X := by
  constructor
  · simpa only [NatTrans.comp_app] using
      NatTrans.congr_app (NatTrans.congr_app (leftFactor d).fac n) X
  · simpa only [NatTrans.comp_app] using
      NatTrans.congr_app (NatTrans.congr_app (rightFactor d).fac (.op n)) X

-- These are whole Arrow isomorphisms for an arbitrary original map, with both endpoint maps.
example {X Y : C} (f : X ⟶ Y) :
    (CategoryTheory.Arrow.mk (((leftFrame d).map f).app ⦋0⦌) ≅
      CategoryTheory.Arrow.mk ((CofibrantReplacementData.fromGeneration d).Q.map f)) ×
    (CategoryTheory.Arrow.mk (((rightFrame d).map f).app (.op ⦋0⦌)) ≅
      CategoryTheory.Arrow.mk ((FibrantReplacementData.fromGeneration d).R.map f)) := by
  let eL := leftZeroIso d
  let eR := rightZeroIso d
  refine ⟨CategoryTheory.Arrow.isoMk (eL.app X) (eL.app Y) ?_,
    CategoryTheory.Arrow.isoMk (eR.app X).symm (eR.app Y).symm ?_⟩
  · have h := eL.hom.naturality f
    change ((leftFrame d).map f).app ⦋0⦌ ≫ eL.hom.app Y =
      eL.hom.app X ≫ (CofibrantReplacementData.fromGeneration d).Q.map f at h
    exact h.symm
  · have h := eR.inv.naturality f
    change ((rightFrame d).map f).app (.op ⦋0⦌) ≫ eR.inv.app Y =
      eR.inv.app X ≫ (FibrantReplacementData.fromGeneration d).R.map f at h
    exact h.symm

-- The original q and r remain in the two full commuting squares for all degrees.
example {X Y : C} (f : X ⟶ Y) (n : SimplexCategory) :
    CommSq (((augmentation d).app X).app n) (((leftFrame d).map f).app n)
      f (((augmentation d).app Y).app n) ∧
    CommSq f (((coaugmentation d).app X).app (.op n))
      (((coaugmentation d).app Y).app (.op n)) (((rightFrame d).map f).app (.op n)) := by
  constructor
  · refine ⟨?_⟩
    have h := NatTrans.congr_app ((augmentation d).naturality f) n
    simpa only [NatTrans.comp_app, CosimplicialObject.const,
      Functor.const_obj_obj, Functor.const_map_app] using h.symm
  · refine ⟨?_⟩
    have h := NatTrans.congr_app ((coaugmentation d).naturality f) (.op n)
    simpa only [NatTrans.comp_app, SimplicialObject.const,
      Functor.const_obj_obj, Functor.const_map_app] using h

-- Source weakness and all original boundary classes are earned from the chosen factors.
example (X : C) (n : SimplexCategory) :
    weakEquivalences C (((augmentation d).app X).app n) ∧
      weakEquivalences C (((coaugmentation d).app X).app (.op n)) ∧
      cofibrations C (ReedyStructure.latchingMap SimplexCategory.reedy
        ((leftFrame d).obj X) n) ∧
      fibrations C (ReedyStructure.matchingMap SimplexCategory.reedyOp
        ((rightFrame d).obj X) (.op n)) :=
  ⟨augmentation_weak d X n, coaugmentation_weak d X (.op n),
    leftFrame_latching_cofibration d X n, rightFrame_matching_fibration d X (.op n)⟩

-- The same actual I-resolution remains a trivial fibration after an actual cofibration change.
example (M₁ : ModelCategory C)
    (hCof : (let : ModelCategory C := M₀; cofibrations C) =
      (let : ModelCategory C := M₁; cofibrations C)) (X : C) (n : SimplexCategory) :
    let p := (let : ModelCategory C := M₀; ((leftResolution d).app X).app n)
    let : ModelCategory C := M₁
    trivialFibrations C p := by
  let : ModelCategory C := M₀
  have hp : trivialFibrations C (((leftResolution d).app X).app n) :=
    leftResolution_trivialFibration d X n
  exact (ModelCategory.trivialFibrations_eq_of_cofibrations_eq M₀ M₁ hCof).le _ hp
