/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.LocallyCartesianClosed.RelativeWalkingSpan
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Clients of disk and jet functors of spans

Every span carries its own chosen pullbacks and pushforward, so the identity of a span compares two
independent choices, with genuine inverse components. A diagonal section, viewed as a morphism
from the span with identity anchors, includes the center into every disk and restricts holonomic
transposes to the center. For the span of types `Bool ← Bool × Bool → Bool` by the two
projections, the structure map of a disk is computed by the target anchor, not the source.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits RelativeWalkingSpan

universe v u

namespace MathlibExtTest.CategoryTheory.LocallyCartesianClosed.RelativeWalkingSpanTests

section Disk

variable {C : Type u} [Category.{v} C] {X : C} {D E F : RelativeWalkingSpan X}

example [ChosenPullbacksAlong D.source] (S : Over X) :
    (D.diskBundle.obj S).hom = ChosenPullbacksAlong.snd S.hom D.source ≫ D.target :=
  rfl

example (f : D ⟶ E) [ChosenPullbacksAlong D.source] [ChosenPullbacksAlong E.source]
    (S : Over X) :
    ((Hom.diskMap f).app S).left ≫ ChosenPullbacksAlong.fst S.hom E.source =
        ChosenPullbacksAlong.fst S.hom D.source ∧
      ((Hom.diskMap f).app S).left ≫ ChosenPullbacksAlong.snd S.hom E.source =
        ChosenPullbacksAlong.snd S.hom D.source ≫ f.carrierMap :=
  ⟨Hom.diskMap_app_left_fst f S, Hom.diskMap_app_left_snd f S⟩

example [ChosenPullbacksAlong D.source] [ChosenPullbacksAlong E.source]
    [ChosenPullbacksAlong F.source] (f : D ⟶ E) (g : E ⟶ F) :
    Hom.diskMap (f ≫ g) = Hom.diskMap f ≫ Hom.diskMap g :=
  Hom.diskMap_comp f g

-- Two independent chosen pullbacks along one anchor are compared by mutually inverse maps.
example (p q : ChosenPullbacksAlong D.source) :
    (@diskIso C _ X D D p q (Iso.refl D)).hom ≫ (@diskIso C _ X D D p q (Iso.refl D)).inv =
      𝟙 _ :=
  (@diskIso C _ X D D p q (Iso.refl D)).hom_inv_id

example (p q : ChosenPullbacksAlong D.source) (S : Over X) :
    ((@diskIso C _ X D D p q (Iso.refl D)).inv.app S).left ≫
        @ChosenPullbacksAlong.fst C _ _ _ _ S.hom D.source p =
      @ChosenPullbacksAlong.fst C _ _ _ _ S.hom D.source q := by
  simp

-- The center of every disk of a reflexive span.
example [ChosenPullbacksAlong (𝟙 X)] [ChosenPullbacksAlong D.source] (r : D.Reflexive)
    (S : Over X) :
    ((Hom.diskMap (reflexiveEquivHom D r)).app S).left ≫
        ChosenPullbacksAlong.snd S.hom D.source =
      ChosenPullbacksAlong.snd S.hom (𝟙 X) ≫ r.diagonal :=
  Hom.diskMap_app_left_snd _ S

end Disk

section Jet

variable {C : Type u} [Category.{v} C] {X : C} {D E F : RelativeWalkingSpan X}
variable [ChosenPullbacksAlong D.source] [ExponentiableMorphism D.source]
  [ChosenPullbacksAlong D.target]
variable [ChosenPullbacksAlong E.source] [ExponentiableMorphism E.source]
  [ChosenPullbacksAlong E.target]
variable [ChosenPullbacksAlong F.source] [ExponentiableMorphism F.source]
  [ChosenPullbacksAlong F.target]

example (S G : Over X) (j : S ⟶ D.jetBundle.obj G) :
    D.diskJetAdjunction.homEquiv S G ((D.diskJetAdjunction.homEquiv S G).symm j) = j :=
  Equiv.apply_symm_apply _ _

example (f : D ⟶ E) {S G : Over X} (j : S ⟶ E.jetBundle.obj G) :
    (D.diskJetAdjunction.homEquiv S G).symm (j ≫ (Hom.jetMap f).app G) =
      (Hom.diskMap f).app S ≫ (E.diskJetAdjunction.homEquiv S G).symm j :=
  Hom.jetMap_uncurry f j

example (f : D ⟶ E) (g : E ⟶ F) : Hom.jetMap (f ≫ g) = Hom.jetMap g ≫ Hom.jetMap f :=
  Hom.jetMap_comp f g

example : Hom.jetMap (𝟙 D) = 𝟙 D.jetBundle := Hom.jetMap_id

example (e : D ≅ E) : Hom.jetMap e.hom ≫ Hom.jetMap e.inv = 𝟙 E.jetBundle := by
  rw [← jetIso_hom, ← jetIso_inv, Iso.hom_inv_id]

-- Two independent families of choices for one span give inverse jet comparisons.
example (p q : ChosenPullbacksAlong D.source) (r s : ChosenPullbacksAlong D.target)
    (ep : @ExponentiableMorphism C _ D.carrier X D.source p)
    (eq : @ExponentiableMorphism C _ D.carrier X D.source q) :
    (@jetIso C _ X D D p ep r q eq s (Iso.refl D)).inv ≫
        (@jetIso C _ X D D p ep r q eq s (Iso.refl D)).hom = 𝟙 _ :=
  (@jetIso C _ X D D p ep r q eq s (Iso.refl D)).inv_hom_id

example {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G) {S T : Over X} (a : T ⟶ S) :
    a ≫ D.sectionTranspose σ S = D.sectionTranspose σ T :=
  sectionTranspose_naturality σ a

example {G G' : Over X} (σ : Over.mk (𝟙 X) ⟶ G) (g : G ⟶ G') (S : Over X) :
    D.sectionTranspose (σ ≫ g) S = D.sectionTranspose σ S ≫ D.jetBundle.map g :=
  sectionTranspose_comp σ g S

example {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G) (S : Over X) :
    (D.diskJetAdjunction.homEquiv S G).symm (D.sectionTranspose σ S) =
      Over.mkIdTerminal.from (D.diskBundle.obj S) ≫ σ :=
  homEquiv_symm_sectionTranspose σ S

-- Restricting the transpose of a section to the center of a reflexive span.
example [ChosenPullbacksAlong (𝟙 X)] [ExponentiableMorphism (𝟙 X)] (r : D.Reflexive)
    {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G) (S : Over X) :
    D.sectionTranspose σ S ≫ (Hom.jetMap (reflexiveEquivHom D r)).app G =
      (refl X).sectionTranspose σ S :=
  Hom.sectionTranspose_jetMap _ σ S

end Jet

section Types

/-- The span `Bool ← Bool × Bool → Bool` by the two projections. -/
abbrev pairSpan : RelativeWalkingSpan (Bool : Type) where
  carrier := Bool × Bool
  source := ↾Prod.fst
  target := ↾Prod.snd

/-- Limit-chosen pullbacks along the source anchor of `pairSpan`. -/
@[instance_reducible]
def pairSourcePullbacks : ChosenPullbacksAlong pairSpan.source :=
  ChosenPullbacksAlong.ofHasPullbacksAlong _

attribute [local instance] pairSourcePullbacks

-- The point `(true, (true, false))` of the disk at `Bool` lies over `false`, the second
-- coordinate given by the target anchor.
example :
    ChosenPullbacksAlong.lift (f := (Over.mk (𝟙 (Bool : Type))).hom) (g := pairSpan.source)
        (↾(fun _ : Unit => true)) (↾(fun _ : Unit => (true, false))) rfl ≫
        (pairSpan.diskBundle.obj (Over.mk (𝟙 (Bool : Type)))).hom =
      ↾(fun _ : Unit => false) := by
  rw [show (pairSpan.diskBundle.obj (Over.mk (𝟙 (Bool : Type)))).hom =
      ChosenPullbacksAlong.snd (Over.mk (𝟙 (Bool : Type))).hom pairSpan.source ≫
        pairSpan.target from rfl]
  simp only [ChosenPullbacksAlong.lift_snd_assoc]
  rfl

end Types

end MathlibExtTest.CategoryTheory.LocallyCartesianClosed.RelativeWalkingSpanTests
