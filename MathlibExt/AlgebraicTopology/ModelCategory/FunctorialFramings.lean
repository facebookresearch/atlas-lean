/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData
public import MathlibExt.AlgebraicTopology.ModelCategory.FramingCoefficientFactory
public import MathlibExt.AlgebraicTopology.ModelCategory.FramingEndpointBoundaries
public import MathlibExt.AlgebraicTopology.ModelCategory.Reedy
public import MathlibExt.CategoryTheory.Reedy.FactorizationCorners
public import MathlibExt.CategoryTheory.Reedy.DegreeZero
public import MathlibExt.CategoryTheory.Reedy.Corner
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Functorial frames on cofibrant and fibrant replacements

Chosen functorial factorizations of coefficient maps determine a cosimplicial
frame on `Q X` and a simplicial frame on `R X`, naturally in `X`. Degree zero
identifies with the replacement, not with `X`. Composing the maps to and from
the constant replacement diagrams with `Q X ⟶ X` and `X ⟶ R X` gives Reedy
cofibrant and Reedy fibrant weakly constant resolutions of `X`.

## References

* [M. Hovey, *Model Categories*](https://doi.org/10.1090/surv/063),
  Definition 5.2.7 and Theorem 5.2.8.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe uC vC
open CategoryTheory Limits MorphismProperty Simplicial
open CategoryTheory.SimplicialObject.CofreeMatching (cofree)

namespace HomotopicalAlgebra.FunctorialFramings

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C))
  (Ff : FunctorialFactorizationData (trivialCofibrations C) (fibrations C))

local notation "QData" => CofibrantReplacementData.ofFunctorialFactorization
local notation "RData" => FibrantReplacementData.ofFunctorialFactorization

namespace FrameEndpoints
open FramingEndpoints
/-- The same original chosen Q functor acts on every cosimplicial endpoint diagram. -/
abbrev originalLeft : C ⥤ CosimplicialObject C := (QData Fc).Q ⋙
  leftFree

/-- The same original chosen R functor acts on every simplicial endpoint diagram. -/
abbrev originalRight : C ⥤ SimplicialObject C := (RData Ff).R ⋙
  cofree 0

/-- Every original Q object is retained as the coefficient of the left endpoint diagram. -/
theorem originalLeft_obj (X : C) : (originalLeft Fc).obj X = leftFree.obj
  ((QData Fc).Q.obj X) := rfl

/-- Every original Q map is retained as the whole left endpoint diagram map. -/
theorem originalLeft_map {X Y : C} (f : X ⟶ Y) :
    (originalLeft Fc).map f = leftFree.map ((QData Fc).Q.map f)
      := rfl

/-- Every original R object is retained as the coefficient of the right endpoint diagram. -/
theorem originalRight_obj (X : C) : (originalRight Ff).obj X = (cofree 0).obj
  ((RData Ff).R.obj X) := rfl

/-- Every original R map is retained as the whole right endpoint diagram map. -/
theorem originalRight_map {X Y : C} (f : X ⟶ Y) :
    (originalRight Ff).map f = (cofree 0).map ((RData Ff).R.map f)
      := rfl

/-- The original whole fold is restricted along the same original chosen Q. -/
def originalCosimplicialFold : originalLeft Fc ⟶ (QData Fc).Q ⋙
  CosimplicialObject.const C :=
  Functor.whiskerLeft (QData Fc).Q cosimplicialFold

/-- The original whole diagonal is restricted along the same original chosen R. -/
def originalSimplicialDiagonal : (RData Ff).R ⋙
  SimplicialObject.const C ⟶ originalRight Ff :=
  Functor.whiskerLeft (RData Ff).R simplicialDiagonal

/-- The left chosen endpoint in degree zero retains the same original Q functor. -/
def originalLeftZeroIso : originalLeft Fc ⋙ (evaluation SimplexCategory C).obj ⦋0⦌ ≅
  (QData Fc).Q :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (QData Fc).Q leftDegreeZeroIso ≪≫
    Functor.rightUnitor _

/-- The right chosen endpoint in degree zero retains the same original R functor. -/
def originalRightZeroIso :
    originalRight Ff ⋙ (evaluation SimplexCategoryᵒᵖ C).obj (Opposite.op ⦋0⦌) ≅
      (RData Ff).R :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (RData Ff).R
    rightDegreeZeroIso ≪≫ Functor.rightUnitor _

/-- The chosen left degree-zero isomorphism is the unchanged original Q fold. -/
theorem originalLeftZeroIso_hom (X : C) :
    (originalLeftZeroIso Fc).hom.app X =
      ((cosimplicialFold (C := C)).app ((QData Fc).Q.obj X)).app
        ⦋0⦌ := by
  simp [originalLeftZeroIso, leftDegreeZeroIso_hom]

/-- The inverse of the right endpoint’s degree-zero isomorphism is the diagonal. -/
theorem originalRightZeroIso_inv (X : C) :
    (originalRightZeroIso Ff).inv.app X =
      ((simplicialDiagonal (C := C)).app ((RData Ff).R.obj X)).app
        (Opposite.op ⦋0⦌) := by
  simp [originalRightZeroIso, rightDegreeZeroIso_inv]


end FrameEndpoints

/-- The unchanged original chosen-Q fold, with its parameter and degree variables flipped. -/
def leftEndpointArrow : (FrameEndpoints.originalLeft Fc).flip ⟶
    ((QData Fc).Q ⋙ CosimplicialObject.const C).flip :=
  (flipFunctor C SimplexCategory C).map (FrameEndpoints.originalCosimplicialFold Fc)

/-- The diagonal on `R`, with degree as the outer functor variable. -/
def rightEndpointArrow : ((RData Ff).R ⋙ SimplicialObject.const
  C).flip ⟶
    (FrameEndpoints.originalRight Ff).flip :=
  (flipFunctor C SimplexCategoryᵒᵖ C).map (FrameEndpoints.originalSimplicialDiagonal Ff)

/-- Factor the fold from the free cosimplicial object on `Q X` to the constant diagram on `Q X`
as a Reedy cofibration followed by a Reedy trivial fibration, naturally in `X`. -/
def leftFactor :
    MapFactorizationData
      (ReedyStructure.latchingClass SimplexCategory.reedy
        ((cofibrations C).functorCategory C))
      (ReedyStructure.matchingClass SimplexCategory.reedy
        ((trivialFibrations C).functorCategory C)) (leftEndpointArrow Fc) :=
  ReedyStructure.DegreeFactorization.classifiedFactor SimplexCategory.reedy
    (leftEndpointArrow Fc) (fun {_ _} f ↦ FramingCoefficientFactory.cofibrant
      Fc f)

/-- Factor the diagonal from the constant simplicial diagram on `R X` to the cofree simplicial
object on `R X` as a Reedy trivial cofibration followed by a Reedy fibration, naturally in `X`. -/
def rightFactor :
    MapFactorizationData
      (ReedyStructure.latchingClass SimplicialObject.reedyStructure
        ((trivialCofibrations C).functorCategory C))
      (ReedyStructure.matchingClass SimplicialObject.reedyStructure
        ((fibrations C).functorCategory C)) (rightEndpointArrow Ff) :=
  ReedyStructure.DegreeFactorization.classifiedFactor SimplicialObject.reedyStructure
    (rightEndpointArrow Ff) (fun {_ _} f ↦ FramingCoefficientFactory.fibrant
      Ff f)

/-- The cosimplicial frame on `Q X`, functorial in `X`. With `augmentation`, this gives a
Reedy cofibrant, weakly constant resolution of `X`. -/
def leftFrame : C ⥤ CosimplicialObject C := (leftFactor Fc).Z.flip

/-- The simplicial frame on `R X`, functorial in `X`. With `coaugmentation`, this gives a
Reedy fibrant, weakly constant resolution of `X`. -/
def rightFrame : C ⥤ SimplicialObject C := (rightFactor Ff).Z.flip

/-- The actual whole original I source factor into the cosimplicial middle diagram. -/
def fromLeftFree : FrameEndpoints.originalLeft Fc ⟶ leftFrame Fc :=
  (flipFunctor SimplexCategory C C).map (leftFactor Fc).i

/-- The actual whole original I target factor to the same original chosen Q. -/
def leftResolution : leftFrame Fc ⟶ (QData Fc).Q ⋙
  CosimplicialObject.const C :=
  (flipFunctor SimplexCategory C C).map (leftFactor Fc).p

/-- The actual whole original J source factor from the same original chosen R. -/
def rightResolution : (RData Ff).R ⋙ SimplicialObject.const C ⟶
  rightFrame Ff :=
  (flipFunctor SimplexCategoryᵒᵖ C C).map (rightFactor Ff).i

/-- The actual whole original J target factor to the original finite-power endpoint. -/
def toRightFree : rightFrame Ff ⟶ FrameEndpoints.originalRight Ff :=
  (flipFunctor SimplexCategoryᵒᵖ C C).map (rightFactor Ff).p

/-- Both actual I factors recover the unchanged original chosen-Q fold. -/
theorem left_fac : fromLeftFree Fc ≫ leftResolution Fc =
    FrameEndpoints.originalCosimplicialFold Fc := by
  change (flipFunctor SimplexCategory C C).map (leftFactor Fc).i ≫
    (flipFunctor SimplexCategory C C).map (leftFactor Fc).p = _
  rw [← CategoryTheory.Functor.map_comp, (leftFactor Fc).fac]
  rfl

/-- The two simplicial factors compose to the diagonal on `R`. -/
theorem right_fac : rightResolution Ff ≫ toRightFree Ff =
    FrameEndpoints.originalSimplicialDiagonal Ff := by
  change (flipFunctor SimplexCategoryᵒᵖ C C).map (rightFactor Ff).i ≫
    (flipFunctor SimplexCategoryᵒᵖ C C).map (rightFactor Ff).p = _
  rw [← CategoryTheory.Functor.map_comp, (rightFactor Ff).fac]
  rfl

/-- The original chosen-Q endpoint coefficient is a whole natural isomorphism in degree zero. -/
instance leftEndpointArrow_zero_isIso : IsIso ((leftEndpointArrow Fc).app ⦋0⦌) := by
  have h : (leftEndpointArrow Fc).app ⦋0⦌ = (FrameEndpoints.originalLeftZeroIso Fc).hom := by
    apply NatTrans.ext
    funext X
    exact (FrameEndpoints.originalLeftZeroIso_hom Fc X).symm
  rw [h]
  infer_instance

/-- The original chosen-R endpoint coefficient is a whole natural isomorphism in degree zero. -/
instance rightEndpointArrow_zero_isIso :
    IsIso ((rightEndpointArrow Ff).app (Opposite.op ⦋0⦌)) := by
  have h : (rightEndpointArrow Ff).app (Opposite.op ⦋0⦌) =
      (FrameEndpoints.originalRightZeroIso Ff).inv := by
    apply NatTrans.ext
    funext X
    exact (FrameEndpoints.originalRightZeroIso_inv Ff X).symm
  rw [h]
  infer_instance

/-- The actual global I right factor keeps the original Q endpoint in degree zero. -/
instance leftFactor_zero_p_isIso : IsIso ((leftFactor Fc).p.app ⦋0⦌) :=
  ReedyStructure.DegreeFactorization.normalizedTarget_factor_p_isIso_at_bot
    SimplexCategory.reedy (leftEndpointArrow Fc)
    (fun {_ _} f ↦ (Fc.functorCategory C).factorizationData f)
    ⦋0⦌ rfl

/-- The actual global J left factor keeps the original R endpoint in degree zero. -/
instance rightFactor_zero_i_isIso : IsIso ((rightFactor Ff).i.app (Opposite.op ⦋0⦌)) :=
  ReedyStructure.DegreeFactorization.normalizedSource_factor_i_isIso_at_bot
    SimplicialObject.reedyStructure (rightEndpointArrow Ff)
    (fun {_ _} f ↦ (Ff.functorCategory C).factorizationData f)
    (Opposite.op ⦋0⦌) rfl

/-- The actual cosimplicial degree-zero middle is naturally the same original chosen Q. -/
def leftZeroIso : leftFrame Fc ⋙ (evaluation SimplexCategory C).obj ⦋0⦌ ≅
  (QData Fc).Q :=
  CategoryTheory.flipCompEvaluation (leftFactor Fc).Z ⦋0⦌ ≪≫
    @asIso (C ⥤ C) _ _ _ ((leftFactor Fc).p.app ⦋0⦌) (leftFactor_zero_p_isIso Fc) ≪≫
      (Iso.refl _)

/-- The same original chosen R naturally identifies the actual simplicial degree-zero middle. -/
def rightZeroIso : (RData Ff).R ≅ rightFrame Ff ⋙
    (evaluation SimplexCategoryᵒᵖ C).obj (Opposite.op ⦋0⦌) :=
  (Iso.refl _) ≪≫
    @asIso (C ⥤ C) _ _ _ ((rightFactor Ff).i.app (Opposite.op ⦋0⦌))
      (rightFactor_zero_i_isIso Ff) ≪≫
        (CategoryTheory.flipCompEvaluation (rightFactor Ff).Z (Opposite.op ⦋0⦌)).symm

/-- The whole cosimplicial degree-zero identification is the original constructed right factor. -/
theorem leftZeroIso_hom (X : C) :
    (leftZeroIso Fc).hom.app X = ((leftResolution Fc).app X).app ⦋0⦌ := by
  change 𝟙 _ ≫ (((leftFactor Fc).p.app ⦋0⦌).app X) ≫ 𝟙 _ =
    (((leftFactor Fc).p.app ⦋0⦌).app X)
  simp only [Category.id_comp, Category.comp_id]

/-- The whole simplicial degree-zero identification is the original constructed left factor. -/
theorem rightZeroIso_hom (X : C) :
    (rightZeroIso Ff).hom.app X = ((rightResolution Ff).app X).app (Opposite.op ⦋0⦌) := by
  change 𝟙 _ ≫ (((rightFactor Ff).i.app (Opposite.op ⦋0⦌)).app X) ≫ 𝟙 _ =
    (((rightFactor Ff).i.app (Opposite.op ⦋0⦌)).app X)
  simp only [Category.id_comp, Category.comp_id]

/-- The actual cosimplicial augmentation retains the same original Q counit. -/
def augmentation : leftFrame Fc ⟶ CosimplicialObject.const C :=
  leftResolution Fc ≫ Functor.whiskerRight (QData Fc).q
    (CosimplicialObject.const C) ≫
    (Functor.leftUnitor (CosimplicialObject.const C)).hom

/-- The actual simplicial coaugmentation retains the same original R unit. -/
def coaugmentation : SimplicialObject.const C ⟶ rightFrame Ff :=
  (Functor.leftUnitor (SimplicialObject.const C)).inv ≫
    Functor.whiskerRight (RData Ff).r (SimplicialObject.const C) ≫
      rightResolution Ff

/-- Every augmentation degree uses the constructed resolution and unchanged original Q counit. -/
theorem augmentation_app (X : C) (j : SimplexCategory) :
    ((augmentation Fc).app X).app j = ((leftResolution Fc).app X).app j ≫
      (QData Fc).q.app X := by
  simp [augmentation]

/-- Every coaugmentation degree uses the unchanged original R unit and constructed resolution. -/
theorem coaugmentation_app (X : C) (j : SimplexCategoryᵒᵖ) :
    ((coaugmentation Ff).app X).app j = (RData Ff).r.app X ≫
      ((rightResolution Ff).app X).app j := by
  change 𝟙 X ≫ (RData Ff).r.app X ≫ ((rightResolution Ff).app
    X).app j = _
  exact Category.id_comp _

/-- The same original Q counit follows the actual natural degree-zero identification. -/
theorem augmentation_zero (X : C) :
    ((augmentation Fc).app X).app ⦋0⦌ = (leftZeroIso Fc).hom.app X ≫
      (QData Fc).q.app X := by
  rw [augmentation_app, leftZeroIso_hom]

/-- The same original R unit precedes the actual natural degree-zero identification. -/
theorem coaugmentation_zero (X : C) :
    ((coaugmentation Ff).app X).app (Opposite.op ⦋0⦌) =
      (RData Ff).r.app X ≫ (rightZeroIso Ff).hom.app X := by
  rw [coaugmentation_app, rightZeroIso_hom]

/-- The same actual cosimplicial resolution has original trivial-fibration components. -/
theorem leftResolution_trivialFibration (X : C) (j : SimplexCategory) :
    trivialFibrations C (((leftResolution Fc).app X).app j) := by
  let f := Functor.whiskerRight (leftFactor Fc).p ((evaluation C C).obj X)
  have hp : ∀ k, trivialFibrations C (ReedyStructure.matchingCorner
      SimplexCategory.reedy f k) := by
    intro k
    exact (ReedyStructure.EvaluationCorners.matching_mem_iff
      SimplexCategory.reedy (leftFactor Fc).p X k (trivialFibrations C)).mp
        ((leftFactor Fc).hp k X)
  exact ReedyModel.component_trivialFibration_of_matchingCorners
    SimplexCategory.reedy f hp j

/-- The same actual simplicial resolution has original trivial-cofibration components. -/
theorem rightResolution_trivialCofibration (X : C) (j : SimplexCategoryᵒᵖ) :
    trivialCofibrations C (((rightResolution Ff).app X).app j) := by
  let f := Functor.whiskerRight (rightFactor Ff).i ((evaluation C C).obj X)
  have hi : ∀ k, trivialCofibrations C (ReedyStructure.latchingCorner
      SimplicialObject.reedyStructure f k) := by
    intro k
    exact (ReedyStructure.EvaluationCorners.latching_mem_iff
      SimplicialObject.reedyStructure (rightFactor Ff).i X k (trivialCofibrations C)).mp
        ((rightFactor Ff).hi k X)
  exact ReedyModel.component_trivialCofibration_of_latchingCorners
    SimplicialObject.reedyStructure f hi j

/-- Every actual cosimplicial resolution map is weak in the same original coefficient model. -/
theorem leftResolution_weak (X : C) (j : SimplexCategory) :
    weakEquivalences C (((leftResolution Fc).app X).app j) :=
  (leftResolution_trivialFibration Fc X j).2

/-- Every actual simplicial resolution map is weak in the same original coefficient model. -/
theorem rightResolution_weak (X : C) (j : SimplexCategoryᵒᵖ) :
    weakEquivalences C (((rightResolution Ff).app X).app j) :=
  (rightResolution_trivialCofibration Ff X j).2

/-- The actual original-Q augmentation is weak at every original degree. -/
theorem augmentation_weak (X : C) (j : SimplexCategory) :
    weakEquivalences C (((augmentation Fc).app X).app j) := by
  rw [augmentation_app]
  exact (weakEquivalences C).comp_mem _ _ (leftResolution_weak Fc X j)
    ((QData Fc).q_trivialFibration X).2

/-- The actual original-R coaugmentation is weak at every original degree. -/
theorem coaugmentation_weak (X : C) (j : SimplexCategoryᵒᵖ) :
    weakEquivalences C (((coaugmentation Ff).app X).app j) := by
  rw [coaugmentation_app]
  exact (weakEquivalences C).comp_mem _ _
    ((RData Ff).r_trivialCofibration X).2 (rightResolution_weak Ff
      X j)

/-- Every original cosimplicial structure map of the actual left resolution is weak. -/
theorem leftFrame_map_weak (X : C) {i j : SimplexCategory} (g : i ⟶ j) :
    weakEquivalences C (((leftFrame Fc).obj X).map g) := by
  have hn : ((leftFrame Fc).obj X).map g ≫ ((leftResolution Fc).app X).app j =
      ((leftResolution Fc).app X).app i :=
    (((leftResolution Fc).app X).naturality g).trans (Category.comp_id _)
  exact (weakEquivalences C).of_postcomp (W' := weakEquivalences C)
    (((leftFrame Fc).obj X).map g) (((leftResolution Fc).app X).app j)
    (leftResolution_weak Fc X j) (hn.symm ▸ leftResolution_weak Fc X i)

/-- Every original simplicial structure map of the actual right resolution is weak. -/
theorem rightFrame_map_weak (X : C) {i j : SimplexCategoryᵒᵖ} (g : i ⟶ j) :
    weakEquivalences C (((rightFrame Ff).obj X).map g) := by
  have hn : ((rightResolution Ff).app X).app i ≫ ((rightFrame Ff).obj X).map g =
      ((rightResolution Ff).app X).app j :=
    (((rightResolution Ff).app X).naturality g).symm.trans (Category.id_comp _)
  exact (weakEquivalences C).of_precomp (W' := weakEquivalences C)
    (((rightResolution Ff).app X).app i) (((rightFrame Ff).obj X).map g)
    (rightResolution_weak Ff X i) (hn.symm ▸ rightResolution_weak Ff X j)

/-- The actual left degree-zero object is cofibrant through the same original Q isomorphism. -/
theorem leftFrame_zero_isCofibrant (X : C) :
    IsCofibrant (((leftFrame Fc).obj X).obj ⦋0⦌) := by
  let _ := (QData Fc).q_cofibrant X
  exact isCofibrant_of_cofibration ((leftZeroIso Fc).app X).inv

/-- The actual right degree-zero object is fibrant through the same original R isomorphism. -/
theorem rightFrame_zero_isFibrant (X : C) :
    IsFibrant (((rightFrame Ff).obj X).obj (Opposite.op ⦋0⦌)) := by
  let _ := (RData Ff).r_fibrant X
  exact isFibrant_of_fibration ((rightZeroIso Ff).app X).inv

/-- The actual least-degree left latching map is a cofibration from its original empty boundary. -/
theorem leftFrame_latching_zero (X : C) :
    cofibrations C (ReedyStructure.latchingMap SimplexCategory.reedy
      ((leftFrame Fc).obj X) ⦋0⦌) := by
  have hI : IsInitial (colimit (SimplexCategory.reedy.latchingDiagram
      ((leftFrame Fc).obj X) ⦋0⦌)) :=
    isColimitEquivIsInitialOfIsEmpty C (colimit.cocone _) (colimit.isColimit _)
  exact (cofibration_iff _).mp
    ((isCofibrant_iff_of_isInitial _ hI).mp (leftFrame_zero_isCofibrant Fc X))

/-- The actual least-degree right matching map is a fibration to its original empty boundary. -/
theorem rightFrame_matching_zero (X : C) :
    fibrations C (ReedyStructure.matchingMap SimplicialObject.reedyStructure
      ((rightFrame Ff).obj X) (Opposite.op ⦋0⦌)) := by
  have hT : IsTerminal (limit (SimplicialObject.reedyStructure.matchingDiagram
      ((rightFrame Ff).obj X) (Opposite.op ⦋0⦌))) :=
    isLimitEquivIsTerminalOfIsEmpty C (limit.cone _) (limit.isLimit _)
  exact (fibration_iff _).mp
    ((isFibrant_iff_of_isTerminal _ hT).mp (rightFrame_zero_isFibrant Ff X))

/-- Every actual positive-degree left latching map is a cofibration from the original I corner. -/
theorem leftFrame_latching_positive (X : C) (j : SimplexCategory) (hj : 0 < j.len) :
    cofibrations C (ReedyStructure.latchingMap SimplexCategory.reedy
      ((leftFrame Fc).obj X) j) := by
  let f := (fromLeftFree Fc).app X
  have hi : cofibrations C (ReedyStructure.latchingCorner SimplexCategory.reedy f j) :=
    (ReedyStructure.EvaluationCorners.latching_mem_iff
      SimplexCategory.reedy (leftFactor Fc).i X j (cofibrations C)).mp ((leftFactor Fc).hi j X)
  let _ : IsIso (ReedyStructure.latchingMap SimplexCategory.reedy
      ((FrameEndpoints.originalLeft Fc).obj X) j) :=
    FramingEndpoints.leftFreeLatchingMap_isIso ((QData Fc).Q.obj
      X) j hj
  let i := pushout.inr
    (ReedyStructure.latchingMap SimplexCategory.reedy ((FrameEndpoints.originalLeft Fc).obj X) j)
    (colimMap (SimplexCategory.reedy.latchingTransformation f j))
  let _ : IsIso i := by dsimp only [i]; infer_instance
  rw [← ReedyStructure.latchingCorner_inr SimplexCategory.reedy f j]
  exact (cofibrations C).comp_mem _ _ ((cofibrations C).of_isIso i) hi

/-- Every actual positive-degree right matching map is a fibration from the original J corner. -/
theorem rightFrame_matching_positive (X : C) (j : SimplexCategoryᵒᵖ) (hj : 0 < j.unop.len) :
    fibrations C (ReedyStructure.matchingMap SimplicialObject.reedyStructure
      ((rightFrame Ff).obj X) j) := by
  let f := (toRightFree Ff).app X
  have hp : fibrations C (ReedyStructure.matchingCorner SimplicialObject.reedyStructure f j) :=
    (ReedyStructure.EvaluationCorners.matching_mem_iff
      SimplicialObject.reedyStructure (rightFactor Ff).p X j (fibrations C)).mp
        ((rightFactor Ff).hp j X)
  let _ : IsIso (ReedyStructure.matchingMap SimplicialObject.reedyStructure
      ((FrameEndpoints.originalRight Ff).obj X) j) :=
    FramingEndpoints.rightFreeMatchingMap_isIso ((RData Ff).R.obj
      X) j hj
  let p := pullback.fst
    (limMap (SimplicialObject.reedyStructure.matchingTransformation f j))
    (ReedyStructure.matchingMap SimplicialObject.reedyStructure
      ((FrameEndpoints.originalRight Ff).obj X) j)
  let _ : IsIso p := by dsimp only [p]; infer_instance
  rw [← ReedyStructure.matchingCorner_fst SimplicialObject.reedyStructure f j]
  exact (fibrations C).comp_mem _ _ hp ((fibrations C).of_isIso p)

/-- Every original left latching boundary of the actual chosen resolution is a cofibration. -/
theorem leftFrame_latching_cofibration (X : C) (j : SimplexCategory) :
    cofibrations C (ReedyStructure.latchingMap SimplexCategory.reedy
      ((leftFrame Fc).obj X) j) := by
  by_cases hj : j.len = 0
  · have h : j = ⦋0⦌ := SimplexCategory.ext hj
    subst j
    exact leftFrame_latching_zero Fc X
  · exact leftFrame_latching_positive Fc X j (Nat.pos_of_ne_zero hj)

/-- Every original right matching boundary of the actual chosen resolution is a fibration. -/
theorem rightFrame_matching_fibration (X : C) (j : SimplexCategoryᵒᵖ) :
    fibrations C (ReedyStructure.matchingMap SimplicialObject.reedyStructure
      ((rightFrame Ff).obj X) j) := by
  by_cases hj : j.unop.len = 0
  · have h : j = Opposite.op ⦋0⦌ := Opposite.unop_injective (SimplexCategory.ext hj)
    subst j
    exact rightFrame_matching_zero Ff X
  · exact rightFrame_matching_positive Ff X j (Nat.pos_of_ne_zero hj)


end HomotopicalAlgebra.FunctorialFramings
