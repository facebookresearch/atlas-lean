/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Codex

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceAssociator
public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceUnit

/-!
# Computation of the derived associator and unitors

In a monoidal model category with tensor criteria and functorial cofibrant replacement `Q`,
the maps `qX ⊗ qY` define comparisons from the derived tensor to the projected tensor at
arbitrary objects. Cofibrancy of both objects is sufficient for these comparisons to be
isomorphisms.

The nested comparisons commute with the associator. On three cofibrant objects they identify
the derived associator with the projected associator. The derived unitors are the ordinary
comparisons at the tensor unit followed by the projected unitors; the triangle calculation
requires cofibrancy only of its two variable objects.

See Hovey, *Model Categories*, Theorem 4.3.2.
-/


@[expose] public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory MorphismProperty Functor BraidedCategory
open scoped MonoidalClosed

namespace HomotopicalAlgebra.DerivedTensorSource

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C]

local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)
local notation "π" => MorphismProperty.Q (weakEquivalences C)

/-- The localization comparison from the left-bracketed derived tensor to `π(Q(QX ⊗ QY) ⊗ QZ)`. -/
def leftBracketComparison (d : CofibrantReplacementData (C := C)) (X Y Z : C) :
    ((tensor d).obj (((tensor d).obj ((π).obj X)).obj ((π).obj Y))).obj ((π).obj Z) ≅
      (π).obj (d.Q.obj (d.Q.obj X ⊗ d.Q.obj Y) ⊗ d.Q.obj Z) :=
  (((Localization.Lifting₃.iso π π π (weakEquivalences C) (weakEquivalences C)
    (weakEquivalences C) (rawLeftBracket d)
    (bifunctorComp₁₂ (tensor d) (tensor d))).app X).app Y).app Z

/-- The localization comparison from the right-bracketed derived tensor to `π(QX ⊗ Q(QY ⊗ QZ))`. -/
def rightBracketComparison (d : CofibrantReplacementData (C := C)) (X Y Z : C) :
    ((tensor d).obj ((π).obj X)).obj (((tensor d).obj ((π).obj Y)).obj ((π).obj Z)) ≅
      (π).obj (d.Q.obj X ⊗ d.Q.obj (d.Q.obj Y ⊗ d.Q.obj Z)) :=
  (((Localization.Lifting₃.iso π π π (weakEquivalences C) (weakEquivalences C)
    (weakEquivalences C) (rawRightBracket d)
    (bifunctorComp₂₃ (tensor d) (tensor d))).app X).app Y).app Z

/-- The left-bracket comparison is the inner replacement comparison followed by the outer
replacement comparison. -/
theorem leftBracketComparison_hom (d : CofibrantReplacementData (C := C)) (X Y Z : C) :
    (leftBracketComparison d X Y Z).hom =
      ((tensor d).map (comparison d X Y).hom).app ((π).obj Z) ≫
        (comparison d (d.Q.obj X ⊗ d.Q.obj Y) Z).hom := by
  dsimp [leftBracketComparison, leftBracketLifting, Localization.Lifting₃.bifunctorComp₁₂,
    comparison, projectionIso]
  rfl

/-- The right-bracket comparison is the inner replacement comparison followed by the outer
replacement comparison. -/
theorem rightBracketComparison_hom (d : CofibrantReplacementData (C := C)) (X Y Z : C) :
    (rightBracketComparison d X Y Z).hom =
      ((tensor d).obj ((π).obj X)).map (comparison d Y Z).hom ≫
        (comparison d X (d.Q.obj Y ⊗ d.Q.obj Z)).hom := by
  dsimp [rightBracketComparison, rightBracketLifting, Localization.Lifting₃.bifunctorComp₂₃,
    comparison, projectionIso]
  rfl

/-- At projected objects, the derived associator is the bracket comparison, counit-contraction
associator, and inverse opposite bracket comparison. -/
theorem derivedAssociator_hom_source (d : CofibrantReplacementData (C := C))
    (X Y Z : C) :
    (((derivedAssociator d).hom.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z) =
      (leftBracketComparison d X Y Z).hom ≫
        (((rawBracketAssociator d).hom.app X).app Y).app Z ≫
          (rightBracketComparison d X Y Z).inv :=
  Localization.lift₃NatTrans_app_app_app π π π (weakEquivalences C)
    (weakEquivalences C) (weakEquivalences C) (rawLeftBracket d) (rawRightBracket d)
    (bifunctorComp₁₂ (tensor d) (tensor d)) (bifunctorComp₂₃ (tensor d) (tensor d))
    (rawBracketAssociator d).hom X Y Z

/-- For cofibrant `X,X′,Y`, the tensor computation isomorphism is natural in `f : X ⟶ X′`. -/
@[reassoc]
theorem cofibrantComparison_naturality_left (d : CofibrantReplacementData (C := C))
    {X X' : C} (f : X ⟶ X') (Y : C) [IsCofibrant X] [IsCofibrant X'] [IsCofibrant Y] :
    ((tensor d).map ((π).map f)).app ((π).obj Y) ≫ (cofibrantComparison d X' Y).hom =
      (cofibrantComparison d X Y).hom ≫ (π).map (f ▷ Y) := by
  rw [cofibrantComparison_hom, cofibrantComparison_hom,
    reassoc_of% comparison_naturality_left d f Y]
  have h := cofibrantComparisonMap_naturality d f (𝟙 Y)
  simpa only [CategoryTheory.Functor.map_id, tensorHom_id,
    cofibrantComparisonMap, Category.assoc] using
    (comparison d X Y).hom ≫= h

/-- For cofibrant `X,Y,Y′`, the tensor computation isomorphism is natural in `f : Y ⟶ Y′`. -/
@[reassoc]
theorem cofibrantComparison_naturality_right (d : CofibrantReplacementData (C := C))
    (X : C) {Y Y' : C} (f : Y ⟶ Y') [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Y'] :
    ((tensor d).obj ((π).obj X)).map ((π).map f) ≫ (cofibrantComparison d X Y').hom =
      (cofibrantComparison d X Y).hom ≫ (π).map (X ◁ f) := by
  rw [cofibrantComparison_hom, cofibrantComparison_hom,
    reassoc_of% comparison_naturality_right d X f]
  have h := cofibrantComparisonMap_naturality d (𝟙 X) f
  simpa only [CategoryTheory.Functor.map_id, id_tensorHom,
    cofibrantComparisonMap, Category.assoc] using
    (comparison d X Y).hom ≫= h

/-- The comparison from the derived tensor of `πX,πY` to `π(X ⊗ Y)`, given by the replacement
comparison followed by `π(qX ⊗ qY)`. It is invertible when both objects are cofibrant. -/
def ordinaryComparison (d : CofibrantReplacementData (C := C)) (X Y : C) :
    ((tensor d).obj ((π).obj X)).obj ((π).obj Y) ⟶ (π).obj (X ⊗ Y) :=
  (comparison d X Y).hom ≫ cofibrantComparisonMap d X Y

/-- The comparison from the left-bracketed derived tensor to `π((X ⊗ Y) ⊗ Z)`, applying the
inner and then outer counit-tensor comparison. -/
def leftOrdinaryComparison (d : CofibrantReplacementData (C := C)) (X Y Z : C) :
    ((tensor d).obj (((tensor d).obj ((π).obj X)).obj ((π).obj Y))).obj ((π).obj Z) ⟶
      (π).obj ((X ⊗ Y) ⊗ Z) :=
  ((tensor d).map (ordinaryComparison d X Y)).app ((π).obj Z) ≫
    ordinaryComparison d (X ⊗ Y) Z

/-- The comparison from the right-bracketed derived tensor to `π(X ⊗ (Y ⊗ Z))`, applying the
inner and then outer counit-tensor comparison. -/
def rightOrdinaryComparison (d : CofibrantReplacementData (C := C)) (X Y Z : C) :
    ((tensor d).obj ((π).obj X)).obj (((tensor d).obj ((π).obj Y)).obj ((π).obj Z)) ⟶
      (π).obj (X ⊗ (Y ⊗ Z)) :=
  ((tensor d).obj ((π).obj X)).map (ordinaryComparison d Y Z) ≫
    ordinaryComparison d X (Y ⊗ Z)

/-- The left-bracketed ordinary comparison factors through the left replacement contraction and
`π((qX ⊗ qY) ⊗ qZ)`. -/
theorem leftOrdinaryComparison_contract (d : CofibrantReplacementData (C := C))
    (X Y Z : C) :
    leftOrdinaryComparison d X Y Z = (leftBracketComparison d X Y Z).hom ≫
      (((leftBracketContraction d).app X).app Y).app Z ≫
        (π).map ((d.q.app X ⊗ₘ d.q.app Y) ⊗ₘ d.q.app Z) := by
  let f : d.Q.obj X ⊗ d.Q.obj Y ⟶ X ⊗ Y := d.q.app X ⊗ₘ d.q.app Y
  have hq : d.Q.map f ≫ d.q.app (X ⊗ Y) = d.q.app (d.Q.obj X ⊗ d.Q.obj Y) ≫ f :=
    d.q.naturality f
  have ht : (d.Q.map f ▷ d.Q.obj Z) ≫ (d.q.app (X ⊗ Y) ⊗ₘ d.q.app Z) =
      (d.q.app (d.Q.obj X ⊗ d.Q.obj Y) ▷ d.Q.obj Z) ≫ (f ⊗ₘ d.q.app Z) := by
    simpa only [tensorHom_def, MonoidalCategory.comp_whiskerRight, Category.assoc,
      CategoryTheory.Functor.id_obj] using
      congrArg (fun a => (a ▷ d.Q.obj Z) ≫ ((X ⊗ Y) ◁ d.q.app Z)) hq
  dsimp [leftOrdinaryComparison, ordinaryComparison, cofibrantComparisonMap]
  rw [leftBracketComparison_hom, leftBracketContraction_app]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% comparison_naturality_left d f Z, ← (π).map_comp, ht, (π).map_comp]

/-- The right-bracketed ordinary comparison factors through the right replacement contraction
and `π(qX ⊗ (qY ⊗ qZ))`. -/
theorem rightOrdinaryComparison_contract (d : CofibrantReplacementData (C := C))
    (X Y Z : C) :
    rightOrdinaryComparison d X Y Z = (rightBracketComparison d X Y Z).hom ≫
      (((rightBracketContraction d).app X).app Y).app Z ≫
        (π).map (d.q.app X ⊗ₘ (d.q.app Y ⊗ₘ d.q.app Z)) := by
  let f : d.Q.obj Y ⊗ d.Q.obj Z ⟶ Y ⊗ Z := d.q.app Y ⊗ₘ d.q.app Z
  have hq : d.Q.map f ≫ d.q.app (Y ⊗ Z) = d.q.app (d.Q.obj Y ⊗ d.Q.obj Z) ≫ f :=
    d.q.naturality f
  have ht : (d.Q.obj X ◁ d.Q.map f) ≫ (d.q.app X ⊗ₘ d.q.app (Y ⊗ Z)) =
      (d.Q.obj X ◁ d.q.app (d.Q.obj Y ⊗ d.Q.obj Z)) ≫ (d.q.app X ⊗ₘ f) := by
    simpa only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc,
      CategoryTheory.Functor.id_obj] using
      congrArg (fun a => (d.Q.obj X ◁ a) ≫ (d.q.app X ▷ (Y ⊗ Z))) hq
  dsimp [rightOrdinaryComparison, ordinaryComparison, cofibrantComparisonMap]
  rw [rightBracketComparison_hom, rightBracketContraction_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% comparison_naturality_right d X f, ← (π).map_comp, ht, (π).map_comp]

/-- The counit-contraction associator commutes with the two bracket contractions and the
projected associator at `QX,QY,QZ`. -/
theorem rawBracketAssociator_contract (d : CofibrantReplacementData (C := C))
    (X Y Z : C) :
    (((rawBracketAssociator d).hom.app X).app Y).app Z ≫
        (((rightBracketContraction d).app X).app Y).app Z =
      (((leftBracketContraction d).app X).app Y).app Z ≫
        (π).map (α_ (d.Q.obj X) (d.Q.obj Y) (d.Q.obj Z)).hom := by
  let L := (((leftBracketContractionIso d).app X).app Y).app Z
  let R := (((rightBracketContractionIso d).app X).app Y).app Z
  change (L.hom ≫ (π).map (α_ (d.Q.obj X) (d.Q.obj Y) (d.Q.obj Z)).hom ≫ R.inv) ≫ R.hom =
    L.hom ≫ (π).map (α_ (d.Q.obj X) (d.Q.obj Y) (d.Q.obj Z)).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- For arbitrary `X,Y,Z`, the derived associator commutes with the nested ordinary comparisons
and the projected associator at `X,Y,Z`. -/
@[reassoc]
theorem derivedAssociator_ordinaryComparison (d : CofibrantReplacementData (C := C))
    (X Y Z : C) :
    (((derivedAssociator d).hom.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z) ≫
        rightOrdinaryComparison d X Y Z =
      leftOrdinaryComparison d X Y Z ≫ (π).map (α_ X Y Z).hom := by
  rw [derivedAssociator_hom_source, leftOrdinaryComparison_contract,
    rightOrdinaryComparison_contract]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% rawBracketAssociator_contract d X Y Z]
  have h := (π).congr_map (associator_naturality (d.q.app X) (d.q.app Y) (d.q.app Z))
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.id_obj] at h
  rw [← h]

/-- For cofibrant `X,Y`, the ordinary comparison is the forward map of the tensor computation
isomorphism. -/
theorem ordinaryComparison_cofibrant (d : CofibrantReplacementData (C := C))
    (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    ordinaryComparison d X Y = (cofibrantComparison d X Y).hom := rfl

/-- For three cofibrant objects, the left-bracketed derived tensor is isomorphic to `π((X ⊗ Y) ⊗
Z)`. Tensor cofibrancy gives the required intermediate cofibrant object. -/
def leftCofibrantComparison (d : CofibrantReplacementData (C := C))
    (X Y Z : C) [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z] :
    ((tensor d).obj (((tensor d).obj ((π).obj X)).obj ((π).obj Y))).obj ((π).obj Z) ≅
      (π).obj ((X ⊗ Y) ⊗ Z) := by
  let _ : IsCofibrant (X ⊗ Y) :=
    TensorCriteria.isCofibrant_tensorObj (inferInstance : TensorCriteria C) X Y
  exact ((tensor d).mapIso (cofibrantComparison d X Y)).app ((π).obj Z) ≪≫
    cofibrantComparison d (X ⊗ Y) Z

/-- For three cofibrant objects, the right-bracketed derived tensor is isomorphic to `π(X ⊗ (Y ⊗
Z))`. Tensor cofibrancy gives the required intermediate cofibrant object. -/
def rightCofibrantComparison (d : CofibrantReplacementData (C := C))
    (X Y Z : C) [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z] :
    ((tensor d).obj ((π).obj X)).obj (((tensor d).obj ((π).obj Y)).obj ((π).obj Z)) ≅
      (π).obj (X ⊗ (Y ⊗ Z)) := by
  let _ : IsCofibrant (Y ⊗ Z) :=
    TensorCriteria.isCofibrant_tensorObj (inferInstance : TensorCriteria C) Y Z
  exact ((tensor d).obj ((π).obj X)).mapIso (cofibrantComparison d Y Z) ≪≫
    cofibrantComparison d X (Y ⊗ Z)

/-- The forward map of the left-bracketed computation isomorphism is the left ordinary
comparison. -/
theorem leftCofibrantComparison_hom (d : CofibrantReplacementData (C := C))
    (X Y Z : C) [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z] :
    (leftCofibrantComparison d X Y Z).hom = leftOrdinaryComparison d X Y Z := rfl

/-- The forward map of the right-bracketed computation isomorphism is the right ordinary
comparison. -/
theorem rightCofibrantComparison_hom (d : CofibrantReplacementData (C := C))
    (X Y Z : C) [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z] :
    (rightCofibrantComparison d X Y Z).hom = rightOrdinaryComparison d X Y Z := rfl

/-- For three cofibrant objects, the derived associator is the projected associator conjugated
by the left and right tensor computation isomorphisms. -/
theorem derivedAssociator_cofibrant (d : CofibrantReplacementData (C := C))
    (X Y Z : C) [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z] :
    (((derivedAssociator d).hom.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z) =
      (leftCofibrantComparison d X Y Z).hom ≫ (π).map (α_ X Y Z).hom ≫
        (rightCofibrantComparison d X Y Z).inv := by
  apply (cancel_mono (rightCofibrantComparison d X Y Z).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [leftCofibrantComparison_hom, rightCofibrantComparison_hom]
  exact derivedAssociator_ordinaryComparison d X Y Z

/-- For three cofibrant objects, the inverse derived associator is the projected inverse
associator conjugated by the right and left tensor computation isomorphisms. -/
theorem derivedAssociator_inv_cofibrant (d : CofibrantReplacementData (C := C))
    (X Y Z : C) [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z] :
    (((derivedAssociator d).inv.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z) =
      (rightCofibrantComparison d X Y Z).hom ≫ (π).map (α_ X Y Z).inv ≫
        (leftCofibrantComparison d X Y Z).inv := by
  let A := (((derivedAssociator d).app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z)
  have h : A = leftCofibrantComparison d X Y Z ≪≫ (π).mapIso (α_ X Y Z) ≪≫
      (rightCofibrantComparison d X Y Z).symm := by
    apply Iso.ext
    simpa only [A, Iso.app_hom, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      Category.assoc] using derivedAssociator_cofibrant d X Y Z
  have hi := congrArg (fun e => e.inv) h
  simpa only [A, Iso.app_inv, Iso.trans_inv, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv,
    Category.assoc] using hi

/-- The ordinary tensor comparison is natural in every first-variable map, with arbitrary
objects. -/
@[reassoc]
theorem ordinaryComparison_naturality_left (d : CofibrantReplacementData (C := C))
    {X X' : C} (f : X ⟶ X') (Y : C) :
    ((tensor d).map ((π).map f)).app ((π).obj Y) ≫ ordinaryComparison d X' Y =
      ordinaryComparison d X Y ≫ (π).map (f ▷ Y) := by
  unfold ordinaryComparison
  rw [reassoc_of% comparison_naturality_left d f Y]
  have h := cofibrantComparisonMap_naturality d f (𝟙 Y)
  simpa only [CategoryTheory.Functor.map_id, tensorHom_id, Category.assoc] using
    (comparison d X Y).hom ≫= h

/-- The ordinary tensor comparison is natural in every second-variable map, with arbitrary
objects. -/
@[reassoc]
theorem ordinaryComparison_naturality_right (d : CofibrantReplacementData (C := C))
    (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    ((tensor d).obj ((π).obj X)).map ((π).map f) ≫ ordinaryComparison d X Y' =
      ordinaryComparison d X Y ≫ (π).map (X ◁ f) := by
  unfold ordinaryComparison
  rw [reassoc_of% comparison_naturality_right d X f]
  have h := cofibrantComparisonMap_naturality d (𝟙 X) f
  simpa only [CategoryTheory.Functor.map_id, id_tensorHom, Category.assoc] using
    (comparison d X Y).hom ≫= h

omit [TensorCriteria C] in
/-- The left point-set unit map is `(q_unit ⊗ qX) ≫ λ_X`. -/
theorem leftUnitOriginal_tensorCounit (d : CofibrantReplacementData (C := C)) (X : C) :
    (leftUnitOriginal d).app X = (d.q.app (𝟙_ C) ⊗ₘ d.q.app X) ≫ (λ_ X).hom := by
  rw [leftUnitOriginal_app]
  let qX : d.Q.obj X ⟶ X := d.q.app X
  let qUnit : d.Q.obj (𝟙_ C) ⟶ 𝟙_ C := d.q.app (𝟙_ C)
  change (qUnit ▷ d.Q.obj X) ≫ (λ_ (d.Q.obj X)).hom ≫ qX = (qUnit ⊗ₘ qX) ≫ (λ_ X).hom
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality qX]

omit [TensorCriteria C] in
/-- The right point-set unit map is `(qX ⊗ q_unit) ≫ ρ_X`. -/
theorem rightUnitOriginal_tensorCounit (d : CofibrantReplacementData (C := C)) (X : C) :
    (rightUnitOriginal d).app X = (d.q.app X ⊗ₘ d.q.app (𝟙_ C)) ≫ (ρ_ X).hom := by
  rw [rightUnitOriginal_app]
  let qX : d.Q.obj X ⟶ X := d.q.app X
  let qUnit : d.Q.obj (𝟙_ C) ⟶ 𝟙_ C := d.q.app (𝟙_ C)
  change (d.Q.obj X ◁ qUnit) ≫ (ρ_ (d.Q.obj X)).hom ≫ qX = (qX ⊗ₘ qUnit) ≫ (ρ_ X).hom
  rw [tensorHom_def', Category.assoc, rightUnitor_naturality qX]

/-- At `πX`, the derived left unitor is the ordinary comparison at `(𝟙_ C,X)` followed by the
projected left unitor. -/
theorem derivedLeftUnitor_hom_source (d : CofibrantReplacementData (C := C)) (X : C) :
    (derivedLeftUnitor d).hom.app ((π).obj X) =
      ordinaryComparison d (𝟙_ C) X ≫ (π).map (λ_ X).hom := by
  dsimp [derivedLeftUnitor]
  rw [Localization.liftNatTrans_app]
  change (comparison d (𝟙_ C) X).hom ≫ (leftUnitRaw d).app X ≫ 𝟙 _ = _
  rw [Category.comp_id, leftUnitRaw_app, leftUnitOriginal_tensorCounit, (π).map_comp]
  simp only [ordinaryComparison, cofibrantComparisonMap, Category.assoc]

/-- At `πX`, the derived right unitor is the ordinary comparison at `(X,𝟙_ C)` followed by the
projected right unitor. -/
theorem derivedRightUnitor_hom_source (d : CofibrantReplacementData (C := C)) (X : C) :
    (derivedRightUnitor d).hom.app ((π).obj X) =
      ordinaryComparison d X (𝟙_ C) ≫ (π).map (ρ_ X).hom := by
  dsimp [derivedRightUnitor]
  rw [Localization.liftNatTrans_app]
  change (comparison d X (𝟙_ C)).hom ≫ (rightUnitRaw d).app X ≫ 𝟙 _ = _
  rw [Category.comp_id, rightUnitRaw_app, rightUnitOriginal_tensorCounit, (π).map_comp]
  simp only [ordinaryComparison, cofibrantComparisonMap, Category.assoc]

/-- For cofibrant `X,Y`, the derived associator and unitors satisfy the triangle at `(πX,π(𝟙_
C),πY)`. The unit-replacement witness supplies the required unit comparison. -/
theorem derivedTriangle_cofibrant (d : CofibrantReplacementData (C := C))
    (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    (((derivedAssociator d).hom.app ((π).obj X)).app ((π).obj (𝟙_ C))).app ((π).obj Y) ≫
        ((tensor d).obj ((π).obj X)).map ((derivedLeftUnitor d).hom.app ((π).obj Y)) =
      ((tensor d).map ((derivedRightUnitor d).hom.app ((π).obj X))).app ((π).obj Y) := by
  apply (cancel_mono (cofibrantComparison d X Y).hom).mp
  rw [← ordinaryComparison_cofibrant, derivedLeftUnitor_hom_source, derivedRightUnitor_hom_source]
  simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [ordinaryComparison_naturality_right]
  rw [← Category.assoc
    (((tensor d).obj ((π).obj X)).map (ordinaryComparison d (𝟙_ C) Y))
    (ordinaryComparison d X (𝟙_ C ⊗ Y)) ((π).map (X ◁ (λ_ Y).hom))]
  change (((derivedAssociator d).hom.app ((π).obj X)).app ((π).obj (𝟙_ C))).app ((π).obj Y) ≫
      rightOrdinaryComparison d X (𝟙_ C) Y ≫ (π).map ((X ◁ (λ_ Y).hom)) = _
  rw [derivedAssociator_ordinaryComparison_assoc, ← (π).map_comp, MonoidalCategory.triangle]
  dsimp [leftOrdinaryComparison]
  simp only [Category.assoc]
  rw [← ordinaryComparison_naturality_left]

end HomotopicalAlgebra.DerivedTensorSource
