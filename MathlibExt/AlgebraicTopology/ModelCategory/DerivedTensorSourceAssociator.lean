/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Codex

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceConstructions
public import Mathlib.CategoryTheory.Localization.Trifunctor

/-!
# Associator of the derived tensor

For a monoidal model category equipped with tensor criteria and functorial cofibrant
replacement `Q`, the counits contract `Q(QX ⊗ QY) ⊗ QZ` to `(QX ⊗ QY) ⊗ QZ` and
`QX ⊗ Q(QY ⊗ QZ)` to `QX ⊗ (QY ⊗ QZ)`. Tensor cofibrancy and preservation of weak
equivalences between cofibrant objects make both contractions weak equivalences.

After localization, the left contraction, the associator at `QX,QY,QZ`, and the inverse
right contraction form a natural isomorphism between the two bracketed derived tensors.
Three-variable localization descends it to the associator on `Ho`.

See Hovey, *Model Categories*, Theorem 4.3.2.
-/


@[expose] public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory MorphismProperty Functor
open scoped MonoidalCategory MonoidalClosed

namespace HomotopicalAlgebra.DerivedTensorSource

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C]

local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)
local notation "π" => MorphismProperty.Q (weakEquivalences C)

omit [TensorCriteria C] in
/-- The bifunctor `(X,Y) ↦ X ⊗ QY`. -/
def leftOuter (d : CofibrantReplacementData (C := C)) : C ⥤ C ⥤ C :=
  curriedTensor C ⋙ (whiskeringLeft C C C).obj d.Q

omit [TensorCriteria C] in
/-- The bifunctor `(X,Y) ↦ QX ⊗ Y`. -/
def rightOuter (d : CofibrantReplacementData (C := C)) : C ⥤ C ⥤ C :=
  d.Q ⋙ curriedTensor C

omit [TensorCriteria C] in
/-- The natural counit contraction `QX ⊗ QY ⟶ X ⊗ QY`. -/
def leftOuterContraction (d : CofibrantReplacementData (C := C)) :
    replacedTensor d ⟶ leftOuter d :=
  whiskerRight (whiskerRight d.q (curriedTensor C)) ((whiskeringLeft C C C).obj d.Q) ≫
    (isoWhiskerRight (curriedTensor C).leftUnitor ((whiskeringLeft C C C).obj d.Q)).hom

omit [TensorCriteria C] in
/-- The natural counit contraction `QX ⊗ QY ⟶ QX ⊗ Y`. -/
def rightOuterContraction (d : CofibrantReplacementData (C := C)) :
    replacedTensor d ⟶ rightOuter d :=
  whiskerLeft (d.Q ⋙ curriedTensor C) ((whiskeringLeft C C C).map d.q) ≫
    (d.Q ⋙ curriedTensor C).rightUnitor.hom

omit [TensorCriteria C] in
/-- The projected left-bracketed replacement tensor `π(Q(QX ⊗ QY) ⊗ QZ)`. -/
def rawLeftBracket (d : CofibrantReplacementData (C := C)) : C ⥤ C ⥤ C ⥤ Ho :=
  (postcompose₃.obj π).obj (bifunctorComp₁₂ (replacedTensor d) (replacedTensor d))

omit [TensorCriteria C] in
/-- The projected right-bracketed replacement tensor `π(QX ⊗ Q(QY ⊗ QZ))`. -/
def rawRightBracket (d : CofibrantReplacementData (C := C)) : C ⥤ C ⥤ C ⥤ Ho :=
  (postcompose₃.obj π).obj (bifunctorComp₂₃ (replacedTensor d) (replacedTensor d))

omit [TensorCriteria C] in
/-- The projected left-bracketed tensor `π((QX ⊗ QY) ⊗ QZ)`. -/
def actualLeftBracket (d : CofibrantReplacementData (C := C)) : C ⥤ C ⥤ C ⥤ Ho :=
  (postcompose₃.obj π).obj (bifunctorComp₁₂ (replacedTensor d) (leftOuter d))

omit [TensorCriteria C] in
/-- The projected right-bracketed tensor `π(QX ⊗ (QY ⊗ QZ))`. -/
def actualRightBracket (d : CofibrantReplacementData (C := C)) : C ⥤ C ⥤ C ⥤ Ho :=
  (postcompose₃.obj π).obj (bifunctorComp₂₃ (rightOuter d) (replacedTensor d))

omit [TensorCriteria C] in
/-- The natural projected contraction induced by `q_(QX ⊗ QY) ▷ QZ`. -/
def leftBracketContraction (d : CofibrantReplacementData (C := C)) :
    rawLeftBracket d ⟶ actualLeftBracket d :=
  (postcompose₃.obj π).map
    ((bifunctorComp₁₂Functor.obj (replacedTensor d)).map (leftOuterContraction d))

omit [TensorCriteria C] in
/-- The natural projected contraction induced by `QX ◁ q_(QY ⊗ QZ)`. -/
def rightBracketContraction (d : CofibrantReplacementData (C := C)) :
    rawRightBracket d ⟶ actualRightBracket d :=
  (postcompose₃.obj π).map
    ((bifunctorComp₂₃Functor.map (rightOuterContraction d)).app (replacedTensor d))

omit [TensorCriteria C] in
/-- The left contraction component is `π(q_(QX ⊗ QY) ▷ QZ)`. -/
theorem leftBracketContraction_app (d : CofibrantReplacementData (C := C)) (X Y Z : C) :
    (((leftBracketContraction d).app X).app Y).app Z =
      (π).map (d.q.app (d.Q.obj X ⊗ d.Q.obj Y) ▷ d.Q.obj Z) := by
  dsimp [leftBracketContraction, leftOuterContraction, replacedTensor]
  simp

omit [TensorCriteria C] in
/-- The right contraction component is `π(QX ◁ q_(QY ⊗ QZ))`. -/
theorem rightBracketContraction_app (d : CofibrantReplacementData (C := C))
    (X Y Z : C) :
    (((rightBracketContraction d).app X).app Y).app Z =
      (π).map (d.Q.obj X ◁ d.q.app (d.Q.obj Y ⊗ d.Q.obj Z)) := by
  dsimp [rightBracketContraction, rightOuterContraction, replacedTensor]
  simp

/-- Tensor criteria imply that every left contraction component is invertible in `Ho`, for
arbitrary `X,Y,Z`, since the replacement objects are cofibrant. -/
theorem leftBracketContraction_isIso (d : CofibrantReplacementData (C := C))
    (X Y Z : C) :
    IsIso ((((leftBracketContraction d).app X).app Y).app Z) := by
  rw [leftBracketContraction_app]
  let _ : IsCofibrant (d.Q.obj X) := d.q_cofibrant X
  let _ : IsCofibrant (d.Q.obj Y) := d.q_cofibrant Y
  let _ : IsCofibrant (d.Q.obj Z) := d.q_cofibrant Z
  let pp := (inferInstance : TensorCriteria C)
  let _ : IsCofibrant (d.Q.obj X ⊗ d.Q.obj Y) := pp.isCofibrant_tensorObj _ _
  let _ : IsCofibrant (d.Q.obj (d.Q.obj X ⊗ d.Q.obj Y)) := d.q_cofibrant _
  let q : d.Q.obj (d.Q.obj X ⊗ d.Q.obj Y) ⟶ d.Q.obj X ⊗ d.Q.obj Y := d.q.app _
  let _ : WeakEquivalence q := (weakEquivalence_iff _).mpr (d.q_trivialFibration _).2
  let _ : WeakEquivalence (q ▷ d.Q.obj Z) := pp.whiskerRight_weakEquivalence_of_cofibrant q _
  exact Localization.inverts π (weakEquivalences C) _ WeakEquivalence.mem

/-- Tensor criteria imply that every right contraction component is invertible in `Ho`, for
arbitrary `X,Y,Z`, since the replacement objects are cofibrant. -/
theorem rightBracketContraction_isIso (d : CofibrantReplacementData (C := C))
    (X Y Z : C) :
    IsIso ((((rightBracketContraction d).app X).app Y).app Z) := by
  rw [rightBracketContraction_app]
  let _ : IsCofibrant (d.Q.obj X) := d.q_cofibrant X
  let _ : IsCofibrant (d.Q.obj Y) := d.q_cofibrant Y
  let _ : IsCofibrant (d.Q.obj Z) := d.q_cofibrant Z
  let pp := (inferInstance : TensorCriteria C)
  let _ : IsCofibrant (d.Q.obj Y ⊗ d.Q.obj Z) := pp.isCofibrant_tensorObj _ _
  let _ : IsCofibrant (d.Q.obj (d.Q.obj Y ⊗ d.Q.obj Z)) := d.q_cofibrant _
  let q : d.Q.obj (d.Q.obj Y ⊗ d.Q.obj Z) ⟶ d.Q.obj Y ⊗ d.Q.obj Z := d.q.app _
  let _ : WeakEquivalence q := (weakEquivalence_iff _).mpr (d.q_trivialFibration _).2
  let _ : WeakEquivalence (d.Q.obj X ◁ q) := pp.whiskerLeft_weakEquivalence_of_cofibrant _ q
  exact Localization.inverts π (weakEquivalences C) _ WeakEquivalence.mem

/-- The natural isomorphism obtained by localizing the left counit contractions. -/
def leftBracketContractionIso (d : CofibrantReplacementData (C := C)) :
    rawLeftBracket d ≅ actualLeftBracket d := by
  let _ : ∀ X Y Z, IsIso ((((leftBracketContraction d).app X).app Y).app Z) :=
    leftBracketContraction_isIso d
  let _ : ∀ X Y, IsIso (((leftBracketContraction d).app X).app Y) :=
    fun X Y => NatIso.isIso_of_isIso_app _
  let _ : ∀ X, IsIso ((leftBracketContraction d).app X) := fun X => NatIso.isIso_of_isIso_app _
  let _ : IsIso (leftBracketContraction d) := NatIso.isIso_of_isIso_app _
  exact asIso (leftBracketContraction d)

/-- The natural isomorphism obtained by localizing the right counit contractions. -/
def rightBracketContractionIso (d : CofibrantReplacementData (C := C)) :
    rawRightBracket d ≅ actualRightBracket d := by
  let _ : ∀ X Y Z, IsIso ((((rightBracketContraction d).app X).app Y).app Z) :=
    rightBracketContraction_isIso d
  let _ : ∀ X Y, IsIso (((rightBracketContraction d).app X).app Y) :=
    fun X Y => NatIso.isIso_of_isIso_app _
  let _ : ∀ X, IsIso ((rightBracketContraction d).app X) := fun X => NatIso.isIso_of_isIso_app _
  let _ : IsIso (rightBracketContraction d) := NatIso.isIso_of_isIso_app _
  exact asIso (rightBracketContraction d)

/-- The projected associator at `QX,QY,QZ`, natural in all three variables. -/
def actualBracketAssociator (d : CofibrantReplacementData (C := C)) :
    actualLeftBracket d ≅ actualRightBracket d :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents
      (fun Y => NatIso.ofComponents
        (fun Z => (π).mapIso (α_ (d.Q.obj X) (d.Q.obj Y) (d.Q.obj Z))) (by
          intro Z Z' f
          change (π).map ((d.Q.obj X ⊗ d.Q.obj Y) ◁ d.Q.map f) ≫
              (π).map (α_ (d.Q.obj X) (d.Q.obj Y) (d.Q.obj Z')).hom =
            (π).map (α_ (d.Q.obj X) (d.Q.obj Y) (d.Q.obj Z)).hom ≫
              (π).map (d.Q.obj X ◁ (d.Q.obj Y ◁ d.Q.map f))
          rw [← (π).map_comp, ← (π).map_comp]
          exact (π).congr_map (associator_naturality_right _ _ (d.Q.map f)))) (by
        intro Y Y' f
        apply NatTrans.ext
        funext Z
        change (π).map ((d.Q.obj X ◁ d.Q.map f) ▷ d.Q.obj Z) ≫
            (π).map (α_ (d.Q.obj X) (d.Q.obj Y') (d.Q.obj Z)).hom =
          (π).map (α_ (d.Q.obj X) (d.Q.obj Y) (d.Q.obj Z)).hom ≫
            (π).map (d.Q.obj X ◁ (d.Q.map f ▷ d.Q.obj Z))
        rw [← (π).map_comp, ← (π).map_comp]
        exact (π).congr_map (associator_naturality_middle _ (d.Q.map f) _))) (by
      intro X X' f
      apply NatTrans.ext
      funext Y
      apply NatTrans.ext
      funext Z
      change (π).map ((d.Q.map f ▷ d.Q.obj Y) ▷ d.Q.obj Z) ≫
          (π).map (α_ (d.Q.obj X') (d.Q.obj Y) (d.Q.obj Z)).hom =
        (π).map (α_ (d.Q.obj X) (d.Q.obj Y) (d.Q.obj Z)).hom ≫
          (π).map (d.Q.map f ▷ (d.Q.obj Y ⊗ d.Q.obj Z))
      rw [← (π).map_comp, ← (π).map_comp]
      exact (π).congr_map (associator_naturality_left (d.Q.map f) _ _))

/-- The left contraction isomorphism followed by the projected associator and the inverse right
contraction isomorphism. -/
def rawBracketAssociator (d : CofibrantReplacementData (C := C)) :
    rawLeftBracket d ≅ rawRightBracket d :=
  leftBracketContractionIso d ≪≫ actualBracketAssociator d ≪≫ (rightBracketContractionIso d).symm

/-- The left-bracketed derived tensor lifts the projected left-bracketed replacement tensor
through localization in all three variables. -/
instance leftBracketLifting (d : CofibrantReplacementData (C := C)) :
    Localization.Lifting₃ π π π (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
      (rawLeftBracket d) (bifunctorComp₁₂ (tensor d) (tensor d)) := by
  let _ : Localization.Lifting₂ π π (weakEquivalences C) (weakEquivalences C)
      (replacedTensor d ⋙ (whiskeringRight C C Ho).obj π) (tensor d) := by
    change Localization.Lifting₂ π π (weakEquivalences C) (weakEquivalences C) (raw d) (tensor d)
    infer_instance
  exact Localization.Lifting₃.bifunctorComp₁₂ π π π π π
    (weakEquivalences C) (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (replacedTensor d) (replacedTensor d) (tensor d) (tensor d)

/-- The right-bracketed derived tensor lifts the projected right-bracketed replacement tensor
through localization in all three variables. -/
instance rightBracketLifting (d : CofibrantReplacementData (C := C)) :
    Localization.Lifting₃ π π π (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
      (rawRightBracket d) (bifunctorComp₂₃ (tensor d) (tensor d)) := by
  let _ : Localization.Lifting₂ π π (weakEquivalences C) (weakEquivalences C)
      (replacedTensor d ⋙ (whiskeringRight C C Ho).obj π) (tensor d) := by
    change Localization.Lifting₂ π π (weakEquivalences C) (weakEquivalences C) (raw d) (tensor d)
    infer_instance
  exact Localization.Lifting₃.bifunctorComp₂₃ π π π π π
    (weakEquivalences C) (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (replacedTensor d) (replacedTensor d) (tensor d) (tensor d)

/-- The associator between the left- and right-bracketed derived tensors, obtained by
three-variable localization of the counit-contraction isomorphism. -/
def derivedAssociator (d : CofibrantReplacementData (C := C)) :
    bifunctorComp₁₂ (tensor d) (tensor d) ≅ bifunctorComp₂₃ (tensor d) (tensor d) :=
  Localization.lift₃NatIso π π π (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (rawLeftBracket d) (rawRightBracket d)
    (bifunctorComp₁₂ (tensor d) (tensor d)) (bifunctorComp₂₃ (tensor d) (tensor d))
    (rawBracketAssociator d)

end HomotopicalAlgebra.DerivedTensorSource
