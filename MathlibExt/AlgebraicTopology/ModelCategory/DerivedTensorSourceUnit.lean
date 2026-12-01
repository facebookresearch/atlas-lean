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
# Derived unitors from the specified Q-unit replacement

The generic route uses supplied replacement `Data`, `TensorCriteria` and the canonical weak
projection `π`. Transfer the criteria's established two-sided unit witness to the exact
cofibrant object `Q(𝟙)` and trivial-fibration map `q_𝟙`. Its conditions at cofibrant `QX`, the
point-set unitors and `q_X` make the original unit composites weak.

Their images under `π` are invertible and define the derived unitors on `Ho`. The ordinary unit
is not assumed cofibrant, and point-set weak comparisons are not asserted invertible. `R,r` play
no role.

Model-category motivation: Hovey, *Model Categories*, Theorem 4.3.2.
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

/-- Given tensor criteria and replacement `Data d`, transfer the established two-sided witness
to the exact cofibrant `d.Q.obj (𝟙_ C)` and trivial fibration `d.q.app (𝟙_ C)` by its
lifting comparison and weak preservation at cofibrant endpoints. Ordinary-unit cofibrancy is
not required. -/
def chosenUnitWitness (d : GeneratedFunctorialReplacements.Data (C := C)) : WeakUnitWitness C :=
  WeakUnitWitness.withReplacement (inferInstance : TensorCriteria C)
    (TensorCriteria.unitWitness (C := C))
    (show d.Q.obj (𝟙_ C) ⟶ 𝟙_ C from d.q.app (𝟙_ C))
    (d.q_cofibrant _) (d.q_trivialFibration _)

/-- The source of this unit witness is the exact original Q-unit object. -/
theorem chosenUnitWitness_Q (d : GeneratedFunctorialReplacements.Data (C := C)) :
    (chosenUnitWitness d).Q = d.Q.obj (𝟙_ C) := rfl

/-- Its entire unit map is the exact original chosen Q counit. -/
theorem chosenUnitWitness_q (d : GeneratedFunctorialReplacements.Data (C := C)) :
    (chosenUnitWitness d).q = d.q.app (𝟙_ C) := rfl

omit [TensorCriteria C] in
/-- The original left unit transformation uses the Q-unit counit, the original left unitor, and
the input counit. -/
def leftUnitOriginal (d : GeneratedFunctorialReplacements.Data (C := C)) :
    (replacedTensor d).obj (𝟙_ C) ⟶ 𝟭 C :=
  whiskerLeft d.Q ((curriedTensor C).map (d.q.app (𝟙_ C))) ≫
    (isoWhiskerLeft d.Q (leftUnitorNatIso C)).hom ≫ d.Q.rightUnitor.hom ≫ d.q

omit [TensorCriteria C] in
/-- The original right unit transformation retains the same original three maps on the other
side. -/
def rightUnitOriginal (d : GeneratedFunctorialReplacements.Data (C := C)) :
    (replacedTensor d).flip.obj (𝟙_ C) ⟶ 𝟭 C :=
  whiskerLeft d.Q ((tensoringRight C).map (d.q.app (𝟙_ C))) ≫
    (isoWhiskerLeft d.Q (rightUnitorNatIso C)).hom ≫ d.Q.rightUnitor.hom ≫ d.q

omit [TensorCriteria C] in
/-- Every actual left unit component is the original Q-unit tensor map and original
unitor/counit. -/
theorem leftUnitOriginal_app (d : GeneratedFunctorialReplacements.Data (C := C)) (X : C) :
    (leftUnitOriginal d).app X =
      (d.q.app (𝟙_ C) ▷ d.Q.obj X) ≫ (λ_ (d.Q.obj X)).hom ≫ d.q.app X := by
  dsimp [leftUnitOriginal]
  simp

omit [TensorCriteria C] in
/-- Every actual right unit component is the same calculation on the other tensor side. -/
theorem rightUnitOriginal_app (d : GeneratedFunctorialReplacements.Data (C := C)) (X : C) :
    (rightUnitOriginal d).app X =
      (d.Q.obj X ◁ d.q.app (𝟙_ C)) ≫ (ρ_ (d.Q.obj X)).hom ≫ d.q.app X := by
  dsimp [rightUnitOriginal]
  simp

/-- The chosen two-sided unit witness at cofibrant `QX`, the original left unitor and weak
counit `q_X` make the left point-set unit composite weak for every original `X`;
invertibility is asserted only after projection. -/
theorem leftUnitOriginal_weak (d : GeneratedFunctorialReplacements.Data (C := C)) (X : C) :
    weakEquivalences C ((leftUnitOriginal d).app X) := by
  rw [leftUnitOriginal_app]
  apply (weakEquivalences C).comp_mem
  · exact (chosenUnitWitness d).tensor_weak _ (d.q_cofibrant X)
  · exact (weakEquivalences C).comp_mem _ _ (mem_weakEquivalences _) (d.q_trivialFibration X).2

/-- The chosen two-sided unit witness at cofibrant `QX`, the original right unitor and weak
counit `q_X` make the right point-set unit composite weak for every original `X`; the point-
set map need not be invertible. -/
theorem rightUnitOriginal_weak (d : GeneratedFunctorialReplacements.Data (C := C)) (X : C) :
    weakEquivalences C ((rightUnitOriginal d).app X) := by
  rw [rightUnitOriginal_app]
  apply (weakEquivalences C).comp_mem
  · exact (chosenUnitWitness d).tensorLeft_weak _ (d.q_cofibrant X)
  · exact (weakEquivalences C).comp_mem _ _ (mem_weakEquivalences _) (d.q_trivialFibration X).2

omit [TensorCriteria C] in
/-- The entire original left-unit map is localized, retaining all input morphisms. -/
def leftUnitRaw (d : GeneratedFunctorialReplacements.Data (C := C)) :
    (raw d).obj (𝟙_ C) ⟶ π :=
  whiskerRight (leftUnitOriginal d) π ≫ (π).leftUnitor.hom

omit [TensorCriteria C] in
/-- The entire original right-unit map is localized with the same canonical projection. -/
def rightUnitRaw (d : GeneratedFunctorialReplacements.Data (C := C)) :
    (raw d).flip.obj (𝟙_ C) ⟶ π :=
  whiskerRight (rightUnitOriginal d) π ≫ (π).leftUnitor.hom

omit [TensorCriteria C] in
/-- The complete localized left component is the same actual original unit map. -/
theorem leftUnitRaw_app (d : GeneratedFunctorialReplacements.Data (C := C)) (X : C) :
    (leftUnitRaw d).app X = (π).map ((leftUnitOriginal d).app X) := by
  dsimp [leftUnitRaw]
  simp

omit [TensorCriteria C] in
/-- The complete localized right component retains the same original unit map. -/
theorem rightUnitRaw_app (d : GeneratedFunctorialReplacements.Data (C := C)) (X : C) :
    (rightUnitRaw d).app X = (π).map ((rightUnitOriginal d).app X) := by
  dsimp [rightUnitRaw]
  simp

/-- The projected left-unit comparison is invertible for every original `X`, because its point-
set composite is weak under the tensor criteria and the chosen Q-unit witness. -/
theorem leftUnitRaw_isIso (d : GeneratedFunctorialReplacements.Data (C := C)) (X : C) :
    IsIso ((leftUnitRaw d).app X) := by
  rw [leftUnitRaw_app]
  exact Localization.inverts (π) (weakEquivalences C) _ (leftUnitOriginal_weak d X)

/-- The projected right-unit comparison is invertible for every original `X`, because the tensor
criteria and chosen Q-unit witness make its point-set composite weak. This is an isomorphism
assertion in `Ho`. -/
theorem rightUnitRaw_isIso (d : GeneratedFunctorialReplacements.Data (C := C)) (X : C) :
    IsIso ((rightUnitRaw d).app X) := by
  rw [rightUnitRaw_app]
  exact Localization.inverts (π) (weakEquivalences C) _ (rightUnitOriginal_weak d X)

/-- The projections of the original weak left-unit composites form a natural isomorphism in
`Ho`, for the supplied data and transported Q-unit witness. -/
def leftUnitRawIso (d : GeneratedFunctorialReplacements.Data (C := C)) :
    (raw d).obj (𝟙_ C) ≅ π := by
  let _ : ∀ X, IsIso ((leftUnitRaw d).app X) := leftUnitRaw_isIso d
  let _ : IsIso (leftUnitRaw d) := NatIso.isIso_of_isIso_app _
  exact asIso (leftUnitRaw d)

/-- The projections of the original weak right-unit composites form a natural isomorphism in
`Ho`; their inverses are taken after localization. -/
def rightUnitRawIso (d : GeneratedFunctorialReplacements.Data (C := C)) :
    (raw d).flip.obj (𝟙_ C) ≅ π := by
  let _ : ∀ X, IsIso ((rightUnitRaw d).app X) := rightUnitRaw_isIso d
  let _ : IsIso (rightUnitRaw d) := NatIso.isIso_of_isIso_app _
  exact asIso (rightUnitRaw d)

/-- For supplied replacement data and tensor criteria, lift the projected left-unit natural
isomorphism to all homotopy objects and arrows, with unit object `π(𝟙_ C)` and the original
Q-unit map. -/
def derivedLeftUnitor (d : GeneratedFunctorialReplacements.Data (C := C)) :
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
def derivedRightUnitor (d : GeneratedFunctorialReplacements.Data (C := C)) :
    (tensor d).flip.obj ((π).obj (𝟙_ C)) ≅ 𝟭 Ho := by
  let _ : Localization.Lifting π (weakEquivalences C) ((raw d).flip.obj (𝟙_ C))
      ((tensor d).flip.obj ((π).obj (𝟙_ C))) :=
    Localization.Lifting₂.snd π π (weakEquivalences C) (weakEquivalences C)
      (raw d) (tensor d) (𝟙_ C)
  let _ : Localization.Lifting π (weakEquivalences C) π (𝟭 Ho) := ⟨(π).rightUnitor⟩
  exact Localization.liftNatIso π (weakEquivalences C) ((raw d).flip.obj (𝟙_ C)) π
    ((tensor d).flip.obj ((π).obj (𝟙_ C))) (𝟭 Ho) (rightUnitRawIso d)

end HomotopicalAlgebra.DerivedTensorSource
