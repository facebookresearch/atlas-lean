/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.FinitePrismRetractions
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-! Factoring through the target identifies the two middle maps at a terminal old stage. -/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory Limits FinitePrismRetractions
open scoped Simplicial

namespace FinitePrismTargetControl

/-- Factor each arrow as the original arrow followed by the identity of its target. -/
def targetFactor : MorphismProperty.FunctorialFactorizationData (C := SSet.{u}) ⊤ ⊤ where
  Z := Arrow.rightFunc
  i := Arrow.leftToRight
  p := 𝟙 _
  fac := Category.comp_id _
  hi arrow := MorphismProperty.top_apply arrow.hom
  hp arrow := MorphismProperty.top_apply (𝟙 arrow.right)

theorem targetFactor_legs {X Y : SSet.{u}} (arrow : X ⟶ Y) :
    (targetFactor.{u}.factorizationData arrow).i = arrow ∧
      (targetFactor.{u}.factorizationData arrow).p = 𝟙 Y :=
  ⟨rfl, rfl⟩

theorem targetFactor_right_mono {X Y : SSet.{u}} (arrow : X ⟶ Y) :
    Mono (targetFactor.{u}.factorizationData arrow).p := by
  change Mono (𝟙 Y)
  infer_instance

variable {P₀ P₁ : SSet.{u}}
  {t : (Δ[1] : SSet.{u}) ⟶ P₀} {s : P₀ ⟶ P₁} {b : (Δ[2] : SSet.{u}) ⟶ P₁}
  (square : IsPushout t face s b)

/-- If the right factor of `t` is monic, its two postcomposites detect middle-map equality. -/
theorem mapZ_eq_iff_of_right_mono {leftClass rightClass : MorphismProperty SSet.{u}}
    (factors : MorphismProperty.FunctorialFactorizationData leftClass rightClass)
    [Mono (factors.factorizationData t).p] :
    factors.mapZ (retractZero square) = factors.mapZ (retractOne square) ↔
      (factors.factorizationData b).p ≫ (retractZero square).right =
        (factors.factorizationData b).p ≫ (retractOne square).right := by
  refine (cancel_mono (factors.factorizationData t).p).symm.trans ?_
  rw [factors.mapZ_p (retractZero square), factors.mapZ_p (retractOne square)]

theorem targetFactor_maps :
    (targetFactor.{u}.mapZ (attach square) = s) ∧
    (targetFactor.{u}.mapZ (retractZero square) = (retractZero square).right) ∧
    (targetFactor.{u}.mapZ (retractOne square) = (retractOne square).right) :=
  ⟨rfl, rfl, rfl⟩

theorem targetFactor_splits :
    (targetFactor.{u}.mapZ (attach square) ≫ targetFactor.{u}.mapZ (retractZero square) = 𝟙 P₀) ∧
    (targetFactor.{u}.mapZ (attach square) ≫ targetFactor.{u}.mapZ (retractOne square) = 𝟙 P₀) :=
  ⟨(retractZero_legs square).1, (retractOne_legs square).1⟩

theorem targetFactor_middle_eq (terminal : IsTerminal P₀) :
    targetFactor.{u}.mapZ (retractZero square) = targetFactor.{u}.mapZ (retractOne square) := by
  let : Mono (targetFactor.{u}.factorizationData t).p := targetFactor_right_mono t
  exact (mapZ_eq_iff_of_right_mono square targetFactor.{u}).2 (terminal.hom_ext _ _)

/-- The left components remain distinct, whether or not the old stage is terminal. -/
theorem left_retractions_ne : (retractZero square).left ≠ (retractOne square).left := by
  intro sameLeft
  have sameBack : backZero.{u} ≫ t = backOne.{u} ≫ t :=
    congrArg (fun back : (Δ[2] : SSet.{u}) ⟶ Δ[1] => back ≫ t) sameLeft
  have sameRight : (retractZero square).right = (retractOne square).right :=
    square.hom_ext
      ((retractZero_legs square).1.trans (retractOne_legs square).1.symm)
      ((retractZero_legs square).2.trans (sameBack.trans (retractOne_legs square).2.symm))
  exact retractZero_ne_retractOne square (Arrow.hom_ext _ _ sameLeft sameRight)

theorem targetFactor_middle_eq_and_left_ne (terminal : IsTerminal P₀) :
    (targetFactor.{u}.mapZ (retractZero square) = targetFactor.{u}.mapZ (retractOne square)) ∧
      (retractZero square).left ≠ (retractOne square).left :=
  ⟨targetFactor_middle_eq square terminal, left_retractions_ne square⟩

end FinitePrismTargetControl
