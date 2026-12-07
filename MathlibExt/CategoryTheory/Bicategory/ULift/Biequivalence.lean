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

public import MathlibExt.CategoryTheory.Bicategory.ULift
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence
import MathlibExt.CategoryTheory.Bicategory.Equivalence.EqToHom

/-!
# Biequivalence of the independent bicategory universe lifts

Both chosen maps are biessentially surjective and equivalences on their actual
hom categories. The local equivalences reuse the native categorical ULift
equivalence; no strictness of the original bicategory is assumed.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open CategoryTheory
open scoped Bicategory

attribute [local instance] uliftCategory

/-- The exact up pseudofunctor is biessentially surjective and locally an equivalence. -/
theorem universeLiftUp_isBiequivalence.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) :
    letI : Bicategory.{w, v} B := b
    letI : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
      universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    (universeLiftUp.{w, v, u, wL, vL, uL} B b).IsBiequivalence := by
  let : Bicategory.{w, v} B := b
  let : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
    universeLiftBicategory.{w, v, u, wL, vL, uL} B b
  refine { biessSurj := ?_, localEquivalence := ?_ }
  · intro c
    refine ⟨c.down, ?_⟩
    have hc : (universeLiftUp.{w, v, u, wL, vL, uL} B b).obj c.down = c := by
      apply ULift.ext
      rfl
    exact ⟨Bicategory.Equivalence.eqToEquiv hc⟩
  · intro a c
    let E := @ULiftHomULiftCategory.equiv.{wL, vL, w, v}
      (a ⟶ c) (@Bicategory.homCategory B b a c)
    change E.functor.IsEquivalence
    exact CategoryTheory.Equivalence.isEquivalence_functor E

/-- The exact down pseudofunctor is biessentially surjective and locally an equivalence. -/
theorem universeLiftDown_isBiequivalence.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) :
    letI : Bicategory.{w, v} B := b
    letI : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
      universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    (universeLiftDown.{w, v, u, wL, vL, uL} B b).IsBiequivalence := by
  let : Bicategory.{w, v} B := b
  let : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
    universeLiftBicategory.{w, v, u, wL, vL, uL} B b
  refine { biessSurj := ?_, localEquivalence := ?_ }
  · intro c
    refine ⟨(ULift.up c : ULift.{uL} B), ?_⟩
    change Bicategory.IsEquivalent c c
    exact Bicategory.IsEquivalent.refl c
  · intro a c
    let E := @ULiftHomULiftCategory.equiv.{wL, vL, w, v}
      (a.down ⟶ c.down) (@Bicategory.homCategory B b a.down c.down)
    change E.inverse.IsEquivalence
    exact CategoryTheory.Equivalence.isEquivalence_inverse E

end CategoryTheory.Bicategory
