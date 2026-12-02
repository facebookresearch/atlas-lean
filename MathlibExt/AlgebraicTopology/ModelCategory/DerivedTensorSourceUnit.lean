/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Codex

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceConstructions
public import MathlibExt.AlgebraicTopology.ModelCategory.MonoidalUnitReplacementComparison

/-!
# Unitors of the derived tensor

A functorial cofibrant replacement `Q` with natural trivial fibration `q` gives the maps
`Q(𝟙) ⊗ QX ⟶ X` and `QX ⊗ Q(𝟙) ⟶ X` by the replacement maps and coefficient unitors.
The tensor criteria imply that these maps are weak for every object `X`: a unit witness
transfers its two tensor conditions to `q_𝟙` inside each proof.

Localization makes these natural maps invertible. Their factorizations through the homotopy
category give the left and right unitors of the derived tensor, whose unit is the image of
`𝟙`. Ordinary-unit cofibrancy is not assumed.

## References

* M. Hovey, *Model Categories*, Theorem 4.3.2.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory MorphismProperty Functor
open scoped MonoidalClosed

namespace HomotopicalAlgebra.DerivedTensorSource

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C]

local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)
local notation "π" => MorphismProperty.Q (weakEquivalences C)

omit [TensorCriteria C] in
/-- The point-set left unit map is the composite of `q_𝟙 ▷ QX`, the left unitor, and `q_X`. -/
def leftUnitOriginal (d : CofibrantReplacementData (C := C)) :
    (replacedTensor d).obj (𝟙_ C) ⟶ 𝟭 C :=
  whiskerLeft d.Q ((curriedTensor C).map (d.q.app (𝟙_ C))) ≫
    (isoWhiskerLeft d.Q (leftUnitorNatIso C)).hom ≫ d.Q.rightUnitor.hom ≫ d.q

omit [TensorCriteria C] in
/-- The point-set right unit map is the composite of `QX ◁ q_𝟙`, the right unitor, and `q_X`. -/
def rightUnitOriginal (d : CofibrantReplacementData (C := C)) :
    (replacedTensor d).flip.obj (𝟙_ C) ⟶ 𝟭 C :=
  whiskerLeft d.Q ((tensoringRight C).map (d.q.app (𝟙_ C))) ≫
    (isoWhiskerLeft d.Q (rightUnitorNatIso C)).hom ≫ d.Q.rightUnitor.hom ≫ d.q

omit [TensorCriteria C] in
/-- Components of the point-set left unit map. -/
theorem leftUnitOriginal_app (d : CofibrantReplacementData (C := C)) (X : C) :
    (leftUnitOriginal d).app X =
      (d.q.app (𝟙_ C) ▷ d.Q.obj X) ≫ (λ_ (d.Q.obj X)).hom ≫ d.q.app X := by
  dsimp [leftUnitOriginal]
  simp

omit [TensorCriteria C] in
/-- Components of the point-set right unit map. -/
theorem rightUnitOriginal_app (d : CofibrantReplacementData (C := C)) (X : C) :
    (rightUnitOriginal d).app X =
      (d.Q.obj X ◁ d.q.app (𝟙_ C)) ≫ (ρ_ (d.Q.obj X)).hom ≫ d.q.app X := by
  dsimp [rightUnitOriginal]
  simp

/-- The point-set left unit map is weak at every object under the tensor criteria. -/
theorem leftUnitOriginal_weak (d : CofibrantReplacementData (C := C)) (X : C) :
    weakEquivalences C ((leftUnitOriginal d).app X) := by
  rw [leftUnitOriginal_app]
  rcases TensorCriteria.unitWitness (C := C) with ⟨w⟩
  let w' := WeakUnitWitness.withReplacement (inferInstance : TensorCriteria C) w
    (d.q.app (𝟙_ C)) (d.q_cofibrant _) (d.q_trivialFibration _)
  apply (weakEquivalences C).comp_mem
  · exact w'.tensor_weak _ (d.q_cofibrant X)
  · exact (weakEquivalences C).comp_mem _ _ (mem_weakEquivalences _) (d.q_trivialFibration X).2

/-- The point-set right unit map is weak at every object under the tensor criteria. -/
theorem rightUnitOriginal_weak (d : CofibrantReplacementData (C := C)) (X : C) :
    weakEquivalences C ((rightUnitOriginal d).app X) := by
  rw [rightUnitOriginal_app]
  rcases TensorCriteria.unitWitness (C := C) with ⟨w⟩
  let w' := WeakUnitWitness.withReplacement (inferInstance : TensorCriteria C) w
    (d.q.app (𝟙_ C)) (d.q_cofibrant _) (d.q_trivialFibration _)
  apply (weakEquivalences C).comp_mem
  · exact w'.tensorLeft_weak _ (d.q_cofibrant X)
  · exact (weakEquivalences C).comp_mem _ _ (mem_weakEquivalences _) (d.q_trivialFibration X).2

omit [TensorCriteria C] in
/-- The point-set left unit transformation after localization. -/
def leftUnitRaw (d : CofibrantReplacementData (C := C)) :
    (raw d).obj (𝟙_ C) ⟶ π :=
  whiskerRight (leftUnitOriginal d) π ≫ (π).leftUnitor.hom

omit [TensorCriteria C] in
/-- The point-set right unit transformation after localization. -/
def rightUnitRaw (d : CofibrantReplacementData (C := C)) :
    (raw d).flip.obj (𝟙_ C) ⟶ π :=
  whiskerRight (rightUnitOriginal d) π ≫ (π).leftUnitor.hom

omit [TensorCriteria C] in
/-- The complete localized left component is the same actual original unit map. -/
theorem leftUnitRaw_app (d : CofibrantReplacementData (C := C)) (X : C) :
    (leftUnitRaw d).app X = (π).map ((leftUnitOriginal d).app X) := by
  dsimp [leftUnitRaw]
  simp

omit [TensorCriteria C] in
/-- The complete localized right component retains the same original unit map. -/
theorem rightUnitRaw_app (d : CofibrantReplacementData (C := C)) (X : C) :
    (rightUnitRaw d).app X = (π).map ((rightUnitOriginal d).app X) := by
  dsimp [rightUnitRaw]
  simp

/-- The projected left-unit comparison is invertible for every original `X`, because its point-
set composite is weak under the tensor criteria and the chosen Q-unit witness. -/
theorem leftUnitRaw_isIso (d : CofibrantReplacementData (C := C)) (X : C) :
    IsIso ((leftUnitRaw d).app X) := by
  rw [leftUnitRaw_app]
  exact Localization.inverts (π) (weakEquivalences C) _ (leftUnitOriginal_weak d X)

/-- The projected right-unit comparison is invertible for every original `X`, because the tensor
criteria and chosen Q-unit witness make its point-set composite weak. This is an isomorphism
assertion in `Ho`. -/
theorem rightUnitRaw_isIso (d : CofibrantReplacementData (C := C)) (X : C) :
    IsIso ((rightUnitRaw d).app X) := by
  rw [rightUnitRaw_app]
  exact Localization.inverts (π) (weakEquivalences C) _ (rightUnitOriginal_weak d X)

/-- The projections of the original weak left-unit composites form a natural isomorphism in
`Ho`, for the supplied data and transported Q-unit witness. -/
def leftUnitRawIso (d : CofibrantReplacementData (C := C)) :
    (raw d).obj (𝟙_ C) ≅ π := by
  let _ : ∀ X, IsIso ((leftUnitRaw d).app X) := leftUnitRaw_isIso d
  let _ : IsIso (leftUnitRaw d) := NatIso.isIso_of_isIso_app _
  exact asIso (leftUnitRaw d)

/-- The projections of the original weak right-unit composites form a natural isomorphism in
`Ho`; their inverses are taken after localization. -/
def rightUnitRawIso (d : CofibrantReplacementData (C := C)) :
    (raw d).flip.obj (𝟙_ C) ≅ π := by
  let _ : ∀ X, IsIso ((rightUnitRaw d).app X) := rightUnitRaw_isIso d
  let _ : IsIso (rightUnitRaw d) := NatIso.isIso_of_isIso_app _
  exact asIso (rightUnitRaw d)

/-- For supplied replacement data and tensor criteria, lift the projected left-unit natural
isomorphism to all homotopy objects and arrows, with unit object `π(𝟙_ C)` and the original
Q-unit map. -/
def derivedLeftUnitor (d : CofibrantReplacementData (C := C)) :
    (tensor d).obj ((π).obj (𝟙_ C)) ≅ 𝟭 Ho := by
  let _ : Localization.Lifting π (weakEquivalences C) ((raw d).obj (𝟙_ C))
      ((tensor d).obj ((π).obj (𝟙_ C))) :=
    Localization.Lifting₂.fst π π (weakEquivalences C) (weakEquivalences C)
      (raw d) (tensor d) (𝟙_ C)
  let _ : Localization.Lifting π (weakEquivalences C) π (𝟭 Ho) := ⟨(π).rightUnitor⟩
  exact Localization.liftNatIso π (weakEquivalences C) ((raw d).obj (𝟙_ C)) π
    ((tensor d).obj ((π).obj (𝟙_ C))) (𝟭 Ho) (leftUnitRawIso d)

/-- For supplied replacement data and tensor criteria, lift the projected right-unit natural
isomorphism to all homotopy objects and arrows, without assuming the ordinary tensor unit
cofibrant. -/
def derivedRightUnitor (d : CofibrantReplacementData (C := C)) :
    (tensor d).flip.obj ((π).obj (𝟙_ C)) ≅ 𝟭 Ho := by
  let _ : Localization.Lifting π (weakEquivalences C) ((raw d).flip.obj (𝟙_ C))
      ((tensor d).flip.obj ((π).obj (𝟙_ C))) :=
    Localization.Lifting₂.snd π π (weakEquivalences C) (weakEquivalences C)
      (raw d) (tensor d) (𝟙_ C)
  let _ : Localization.Lifting π (weakEquivalences C) π (𝟭 Ho) := ⟨(π).rightUnitor⟩
  exact Localization.liftNatIso π (weakEquivalences C) ((raw d).flip.obj (𝟙_ C)) π
    ((tensor d).flip.obj ((π).obj (𝟙_ C))) (𝟭 Ho) (rightUnitRawIso d)

end HomotopicalAlgebra.DerivedTensorSource
