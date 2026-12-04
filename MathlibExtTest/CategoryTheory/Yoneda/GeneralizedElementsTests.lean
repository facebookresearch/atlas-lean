/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Yoneda.GeneralizedElements
import MathlibExt.CategoryTheory.Yoneda.RepresentableBy
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
# Clients of generalized elements and transported representability

The abstract clients require only the indicated pullback or equalizer. The type clients
restrict along the noninjective map `Bool ⟶ Unit`; restriction need not be monic.
Representability clients keep the value universe independent of the morphism universe.
-/

set_option autoImplicit false

open CategoryTheory Limits

universe v u w

namespace MathlibExtTest.CategoryTheory.Yoneda.GeneralizedElementsTests

section Abstract

variable {C : Type u} [Category.{v} C]

example {W X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g]
    (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g) :
    ((homPullbackEquiv W f g).symm ⟨(a, b), h⟩) ≫ pullback.fst f g = a :=
  pullback.lift_fst _ _ _

example {W₀ W X Y Z : C} (i : W₀ ⟶ W) (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] (p : W₀ ⟶ pullback f g)
    (q : {q : {a : W ⟶ X // i ≫ a = p ≫ pullback.fst f g} ×
        {b : W ⟶ Y // i ≫ b = p ≫ pullback.snd f g} // q.1.1 ≫ f = q.2.1 ≫ g}) :
    ((basedHomPullbackEquiv i f g p).symm q).1 ≫ pullback.snd f g = q.1.2.1 :=
  pullback.lift_snd _ _ _

example {W₀ W X Y : C} (i : W₀ ⟶ W) (f g : X ⟶ Y) [HasEqualizer f g]
    (p : W₀ ⟶ equalizer f g)
    (a : {a : {h : W ⟶ X // i ≫ h = p ≫ equalizer.ι f g} // a.1 ≫ f = a.1 ≫ g}) :
    ((basedHomEqualizerEquiv i f g p).symm a).1 ≫ equalizer.ι f g = a.1.1 :=
  equalizer.lift_ι _ _

end Abstract

section NonmonicRestriction

private abbrev collapse : Bool ⟶ Unit := ↾fun _ ↦ ()

example : ¬ Mono collapse := by
  rw [mono_iff_injective]
  intro h
  have bad : true = false := h (by rfl)
  cases bad

example {X Y Z : Type} (f : X ⟶ Z) (g : Y ⟶ Z) (k : Unit ⟶ pullback f g) :
    ((basedHomPullbackEquiv collapse f g (collapse ≫ k)) ⟨k, rfl⟩).1.1.1 =
      k ≫ pullback.fst f g := rfl

example {X Y : Type} (f g : X ⟶ Y) (k : Unit ⟶ equalizer f g) :
    ((basedHomEqualizerEquiv collapse f g (collapse ≫ k)) ⟨k, rfl⟩).1.1 =
      k ≫ equalizer.ι f g := rfl

end NonmonicRestriction

section Representability

variable {C : Type u} [Category.{v} C] {F G H : Cᵒᵖ ⥤ Type w}
variable {X Y : C} (e : F.RepresentableBy Y)

example (i : F ≅ G) (j : G ≅ H) (f : X ⟶ Y) :
    ((e.ofIso i).ofIso j).homEquiv f =
      (j.app (Opposite.op X)).hom ((i.app (Opposite.op X)).hom (e.homEquiv f)) := by
  simp

example (i : F ≅ G) {α β : G ⟶ H}
    (h : α.app (Opposite.op Y) ((i.app (Opposite.op Y)).hom (e.homEquiv (𝟙 Y))) =
      β.app (Opposite.op Y) ((i.app (Opposite.op Y)).hom (e.homEquiv (𝟙 Y)))) : α = β := by
  apply (e.ofIso i).natTrans_ext
  simpa using h

end Representability

end MathlibExtTest.CategoryTheory.Yoneda.GeneralizedElementsTests
