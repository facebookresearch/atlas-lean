/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module
import MathlibExt.CategoryTheory.Tricategory.Coherence.Kelly

/-!
# Kelly tests

Pin exact types for Kelly coherence under only `TricategoryCells`.
-/

namespace CategoryTheory.KellyTests

open CategoryTheory CategoryTheory.Kelly
open TricategoryStruct TricategoryData TricategoryCells Bicategory

universe x w v u

variable {B : Type u} [TricategoryCells.{x, w, v, u} B] {a : B}

-- unitorsIso has exact type lUnit₂ (𝟙 a) ≅ rUnit₂ (𝟙 a)
example : lUnit₂ (𝟙 a) ≅ rUnit₂ (𝟙 a) := Kelly.unitorsIso

-- unitorsInvIso has exact type lUnit₂Inv (𝟙 a) ≅ rUnit₂Inv (𝟙 a)
example : lUnit₂Inv (𝟙 a) ≅ rUnit₂Inv (𝟙 a) := Kelly.unitorsInvIso

-- conjL pins type
example {X Y : a ⟶ a} (p : X ⟶ Y) :
    lUnit₂Inv X ≫ ((𝟙 a ◁ₜ p) ≫ lUnit₂ Y) ≅ p := Kelly.conjL p

-- conjR pins type
example (η : 𝟙 a ⟶ 𝟙 a) :
    rUnit₂Inv (𝟙 a) ≫ ((η ▷ₜ 𝟙 a) ≫ rUnit₂ (𝟙 a)) ≅ η := Kelly.conjR η

-- conjRviaL pins type
example (η : 𝟙 a ⟶ 𝟙 a) :
    lUnit₂Inv (𝟙 a) ≫ ((η ▷ₜ 𝟙 a) ≫ lUnit₂ (𝟙 a)) ≅ η := Kelly.conjRviaL η

-- Representative cancellation helper types
example {f g : a ⟶ a} {p : f ⟶ g} {q : g ⟶ f} (e : p ≫ q ≅ 𝟙 f) (h : a ⟶ a) :
    (p ▷ₜ h) ≫ (q ▷ₜ h) ≅ 𝟙 (f ≫ h) := Kelly.wrCancel e h

example (f : a ⟶ a) {g h : a ⟶ a} {p : g ⟶ h} {q : h ⟶ g} (e : p ≫ q ≅ 𝟙 g) :
    (f ◁ₜ p) ≫ (f ◁ₜ q) ≅ 𝟙 (f ≫ g) := Kelly.wlCancel f e

example {X : a ⟶ a} {Z W : X ⟶ 𝟙 a ≫ 𝟙 a}
    (Γ : Z ≫ rUnit₂ (𝟙 a) ≅ W ≫ rUnit₂ (𝟙 a)) : Z ≅ W :=
  Kelly.cancelRUnitRight Γ

example {W : a ⟶ a} {Z Z' : 𝟙 a ≫ (𝟙 a ≫ 𝟙 a) ⟶ W}
    (Γ : α_ₜ (𝟙 a) (𝟙 a) (𝟙 a) ≫ Z ≅ α_ₜ (𝟙 a) (𝟙 a) (𝟙 a) ≫ Z') : Z ≅ Z' :=
  Kelly.cancelAssocLeft Γ

example {X Y : a ⟶ a} {p q : X ⟶ Y} (Γ : (𝟙 a ◁ₜ p) ≅ (𝟙 a ◁ₜ q)) : p ≅ q :=
  Kelly.whiskerLeftReflects Γ

end CategoryTheory.KellyTests
