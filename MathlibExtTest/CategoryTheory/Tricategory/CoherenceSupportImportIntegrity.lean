/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Pasting.TensorSquare
import MathlibExt.CategoryTheory.Tricategory.WhiskerCompositorCongr
import MathlibExt.CategoryTheory.Tricategory.Tactic.Coherence
import MathlibExt.CategoryTheory.Tricategory.Coherence.Kelly

/-!
# Tricategory coherence support: import integrity

Ordinary (non-`module`) client of the four support modules
`Tricategory.Pasting.TensorSquare`, `Tricategory.WhiskerCompositorCongr`,
`Tricategory.Tactic.Coherence` and `Tricategory.Coherence.Kelly`.
Each exported theorem of the first two modules is restated with its exact statement and
four independent universe parameters; the other two modules have their own original tests
and are pinned here only by name and type.
-/

namespace CategoryTheory

open Category Bicategory Pseudofunctor

universe x w v u

namespace TricategoryStruct

section TensorSquare

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b c : B}

example {x₀ x₁ : a ⟶ b} (z : x₀ ⟶ x₁)
    {m₀ m₁ m₂ m₃ : b ⟶ c}
    {p p₁ : m₀ ⟶ m₁} {q : m₁ ⟶ m₃}
    {r : m₀ ⟶ m₂} {s s₁ : m₂ ⟶ m₃}
    (N : p ≫ q ≅ r ≫ s) (M : p₁ ≫ q ≅ r ≫ s₁)
    (k : p ≅ p₁) (l : s ≅ s₁)
    (h : (k.hom ▷ q) ≫ M.hom = N.hom ≫ (r ◁ l.hom)) :
    (comp'.map₂Iso ((Iso.refl z).prod k)).hom ▷ (x₁ ◁ₜ q) ≫
        (squareTensorLeft z M).hom =
      (squareTensorLeft z N).hom ≫
        (x₀ ◁ₜ r) ◁ (comp'.map₂Iso ((Iso.refl z).prod l)).hom :=
  squareTensorLeft_vertical_congr z N M k l h

example {m₀ m₁ m₂ m₃ : a ⟶ b}
    {p p₁ : m₀ ⟶ m₁} {q : m₁ ⟶ m₃}
    {r : m₀ ⟶ m₂} {s s₁ : m₂ ⟶ m₃}
    (N : p ≫ q ≅ r ≫ s) (M : p₁ ≫ q ≅ r ≫ s₁)
    (k : p ≅ p₁) (l : s ≅ s₁)
    (h : (k.hom ▷ q) ≫ M.hom = N.hom ≫ (r ◁ l.hom))
    {x₀ x₁ : b ⟶ c} (z : x₀ ⟶ x₁) :
    (comp'.map₂Iso (k.prod (Iso.refl z))).hom ▷ (q ▷ₜ x₁) ≫
        (squareTensorRight M z).hom =
      (squareTensorRight N z).hom ≫
        (r ▷ₜ x₀) ◁ (comp'.map₂Iso (l.prod (Iso.refl z))).hom :=
  squareTensorRight_vertical_congr N M k l h z

end TensorSquare

section CompositorCongr

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

example {a b c : B} {f g h : a ⟶ b}
    {p p' : f ⟶ g} {q q' : g ⟶ h} (hp : p = p') (hq : q = q') (i : b ⟶ c) :
    HEq (whiskerRightComp p q i) (whiskerRightComp p' q' i) :=
  whiskerRightComp_HEq hp hq i

example {a b c : B} (f : a ⟶ b) {g h k : b ⟶ c}
    {p p' : g ⟶ h} {q q' : h ⟶ k} (hp : p = p') (hq : q = q') :
    HEq (whiskerLeftComp f p q) (whiskerLeftComp f p' q') :=
  whiskerLeftComp_HEq f hp hq

example {a b c : B} {f g h k : a ⟶ b}
    {p p' : f ⟶ g} {q q' : g ⟶ h} {r r' : h ⟶ k}
    (hp : p = p') (hq : q = q') (hr : r = r') (i : b ⟶ c) :
    HEq (TricategoryStruct.whiskerRightComp₃ p q r i)
      (TricategoryStruct.whiskerRightComp₃ p' q' r' i) :=
  whiskerRightComp₃_HEq hp hq hr i

example {a b c : B} (f : a ⟶ b) {g h k l : b ⟶ c}
    {p p' : g ⟶ h} {q q' : h ⟶ k} {r r' : k ⟶ l}
    (hp : p = p') (hq : q = q') (hr : r = r') :
    HEq (TricategoryStruct.whiskerLeftComp₃ f p q r)
      (TricategoryStruct.whiskerLeftComp₃ f p' q' r') :=
  whiskerLeftComp₃_HEq f hp hq hr

end CompositorCongr

end TricategoryStruct

end CategoryTheory

/-! ## Name and type pins for the coherence modules -/

#check @CategoryTheory.TricategoricalCoherence
#check @CategoryTheory.TricategoricalCoherence.iso
#check @CategoryTheory.tricategoricalIso
#check @CategoryTheory.tricategoricalComp
#check @CategoryTheory.tricategoricalIsoComp
#check @CategoryTheory.tricategoricalComp_refl
#check @CategoryTheory.Tricat.Coh.rfl'
#check @CategoryTheory.Tricat.Coh.symm'
#check @CategoryTheory.Tricat.Coh.trans'
#check @CategoryTheory.Tricat.map₂Iso'
#check @CategoryTheory.TricategoryStruct.whiskerLeftIso₃'
#check @CategoryTheory.TricategoryStruct.whiskerRightIso₃'
#check @CategoryTheory.TricategoricalCoherence.refl
#check @CategoryTheory.TricategoricalCoherence.assoc
#check @CategoryTheory.TricategoricalCoherence.unitConstraint
#check @CategoryTheory.TricategoricalCoherence.whiskerLeftComp'
#check @CategoryTheory.TricategoricalCoherence.whiskerRightComp'
#check @CategoryTheory.TricategoricalCoherence.tensorComp
#check @CategoryTheory.TricategoricalCoherence.congrWhiskerLeft
#check @CategoryTheory.TricategoricalCoherence.congrWhiskerRight
#check @CategoryTheory.Kelly.lCounit
#check @CategoryTheory.Kelly.rCounit
#check @CategoryTheory.Kelly.rUnitIso
#check @CategoryTheory.Kelly.assocCounit
#check @CategoryTheory.Kelly.stepTriangle
#check @CategoryTheory.Kelly.stepRightUnitorComp
#check @CategoryTheory.Kelly.stepNat
#check @CategoryTheory.Kelly.rUnitNat
#check @CategoryTheory.Kelly.unitorsIso
#check @CategoryTheory.Kelly.unitorsInvIso
#check @CategoryTheory.Kelly.conjRviaL
