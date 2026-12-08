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

import MathlibExt.CategoryTheory.Bicategory.Interchange.Normalized
/-!
# Normalized interchange tests

Bounded regression for `interchange_normalized`. Pins ordinary exchange,
pinned endpoints, inverse cancellation, map₂ variant, transport-aware
refusal, and negative control. All claims honest and bounded.
-/

namespace CategoryTheory.Interchange.NormalizedTests

open CategoryTheory Bicategory CategoryTheory.Interchange.Normalized

universe w v u
variable {B : Type u} [Bicategory.{w, v} B]

theorem twoStrand (a b c : B) (f g : a ⟶ b) (h i : b ⟶ c)
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange_normalized

theorem pinned (a b c : B) (f g : a ⟶ b) (h i : b ⟶ c)
    (η : f ⟶ g) (θ : h ⟶ i) :
    𝟙 (f ≫ h) ⊗≫ f ◁ θ ⊗≫ η ▷ i ⊗≫ 𝟙 (g ≫ i) = η ▷ h ≫ g ◁ θ := by
  interchange_normalized

theorem isoCancel (a b c : B) (f g : a ⟶ b) (h h' : b ⟶ c)
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange_normalized

section Map2
variable {C : Type u} [Bicategory C]
variable {D : Type u} [Bicategory D]

theorem map2Cancel (F : PrelaxFunctor C D) {a b : C} {s t : a ⟶ b}
    (e : s ≅ t) {c : D} {k k' : F.obj b ⟶ c} (θ : k ⟶ k') :
    F.map₂ e.hom ▷ k ≫ F.map t ◁ θ ≫ F.map₂ e.inv ▷ k' = F.map s ◁ θ := by
  interchange_normalized

end Map2

/--
error: interchange_normalized: reduced sides differ in length (2 vs 1)
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (h : f = f) :
    eqToHom h ≫ η = η := by
  interchange_normalized

/--
error: interchange_normalized: no interchange path
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (η θ : f ⟶ f) : η ≫ θ = θ ≫ η := by
  interchange_normalized

end CategoryTheory.Interchange.NormalizedTests
