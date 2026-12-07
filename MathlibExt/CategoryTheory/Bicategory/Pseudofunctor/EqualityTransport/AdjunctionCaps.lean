/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.Isos
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App

/-! # Actual adjointification preserves the selected equality units and counits -/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe u v w uX vX wX uY vY wY

/-- The full chosen right triangle pasting retains both input equality Isos. -/
theorem isEqualityTransport_rightZigzagIso {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    {η : 𝟙 a ≅ f ≫ g} {ε : g ≫ f ≅ 𝟙 b}
    (hη : IsEqualityTransport η) (hε : IsEqualityTransport ε) :
    IsEqualityTransport (rightZigzagIso η ε) := by
  dsimp only [rightZigzagIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  exact isEqualityTransport_trans (isEqualityTransport_whiskerLeft g hη)
    (isEqualityTransport_trans
      (isEqualityTransport_trans
        (isEqualityTransport_whiskerRight (isEqualityTransport_refl g) (f ≫ g))
        (isEqualityTransport_symm (isEqualityTransport_associator g f g)))
      (isEqualityTransport_whiskerRight hε g))

/-- The same original left triangle pasting retains the complete selected equality Isos. -/
theorem isEqualityTransport_leftZigzagIso {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    {η : 𝟙 a ≅ f ≫ g} {ε : g ≫ f ≅ 𝟙 b}
    (hη : IsEqualityTransport η) (hε : IsEqualityTransport ε) :
    IsEqualityTransport (leftZigzagIso η ε) := by
  dsimp only [leftZigzagIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  exact isEqualityTransport_trans (isEqualityTransport_whiskerRight hη f)
    (isEqualityTransport_trans
      (isEqualityTransport_trans (isEqualityTransport_associator f g f)
        (isEqualityTransport_whiskerRight (isEqualityTransport_refl f) (g ≫ f)))
      (isEqualityTransport_whiskerLeft f hε))

/-- The entire actual counit adjointification preserves both original equality transports. -/
theorem isEqualityTransport_adjointifyCounit {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    {η : 𝟙 a ≅ f ≫ g} {ε : g ≫ f ≅ 𝟙 b}
    (hη : IsEqualityTransport η) (hε : IsEqualityTransport ε) :
    IsEqualityTransport (adjointifyCounit η ε) := by
  unfold adjointifyCounit
  exact isEqualityTransport_trans
    (isEqualityTransport_whiskerLeft g
      (isEqualityTransport_trans
        (isEqualityTransport_symm (isEqualityTransport_rightUnitor f))
        (isEqualityTransport_trans
          (isEqualityTransport_rightZigzagIso
            (isEqualityTransport_symm hε) (isEqualityTransport_symm hη))
          (isEqualityTransport_leftUnitor f)))) hε

/-- Evaluating the actual full counit adjointification preserves its original chosen caps. -/
theorem modIsoApp_adjointifyCounit {X : Type uX} [Bicategory.{wX, vX} X]
    {Y : Type uY} [Bicategory.{wY, vY} Y] {F G : X ⥤ᵖ Y}
    {f : F ⟶ G} {g : G ⟶ F} (η : 𝟙 F ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 G) (x : X) :
    modIsoApp (adjointifyCounit η ε) x =
      adjointifyCounit (modIsoApp η x) (modIsoApp ε x) := by
  apply Iso.ext
  rfl

end CategoryTheory
