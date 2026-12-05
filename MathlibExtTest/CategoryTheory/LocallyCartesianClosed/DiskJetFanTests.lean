/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.LocallyCartesianClosed.DiskJetFan
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Clients of disk and jet functors of binary fans

Every fan carries its own chosen pullbacks and pushforward, so the identity of a fan compares two
independent choices, with genuine inverse components. A section of both projections, a morphism
from the fan with identity projections, includes the center into every disk and restricts
section transposes to the center. For the fan of types `Bool ← Bool × Bool → Bool` by the two
projections, the structure map of a disk is computed by the second projection, not the first.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits DiskJetFan

universe v u

namespace MathlibExtTest.CategoryTheory.LocallyCartesianClosed.DiskJetFanTests

section Disk

variable {C : Type u} [Category.{v} C] {X : C} {D E F : BinaryFan X X}

example [ChosenPullbacksAlong D.fst] (S : Over X) :
    ((diskBundle D).obj S).hom = ChosenPullbacksAlong.snd S.hom D.fst ≫ D.snd :=
  rfl

example (f : D ⟶ E) [ChosenPullbacksAlong D.fst] [ChosenPullbacksAlong E.fst] (S : Over X) :
    ((diskMap f).app S).left ≫ ChosenPullbacksAlong.fst S.hom E.fst =
        ChosenPullbacksAlong.fst S.hom D.fst ∧
      ((diskMap f).app S).left ≫ ChosenPullbacksAlong.snd S.hom E.fst =
        ChosenPullbacksAlong.snd S.hom D.fst ≫ f.hom :=
  ⟨diskMap_app_left_fst f S, diskMap_app_left_snd f S⟩

example [ChosenPullbacksAlong D.fst] [ChosenPullbacksAlong E.fst] [ChosenPullbacksAlong F.fst]
    (f : D ⟶ E) (g : E ⟶ F) : diskMap (f ≫ g) = diskMap f ≫ diskMap g :=
  diskMap_comp f g

-- Two independent chosen pullbacks along one projection are compared by mutually inverse maps.
example (p q : ChosenPullbacksAlong D.fst) :
    (@diskIso C _ X D D p q (Iso.refl D)).hom ≫ (@diskIso C _ X D D p q (Iso.refl D)).inv =
      𝟙 _ :=
  (@diskIso C _ X D D p q (Iso.refl D)).hom_inv_id

example (p q : ChosenPullbacksAlong D.fst) (S : Over X) :
    ((@diskIso C _ X D D p q (Iso.refl D)).inv.app S).left ≫
        @ChosenPullbacksAlong.fst C _ _ _ _ S.hom D.fst p =
      @ChosenPullbacksAlong.fst C _ _ _ _ S.hom D.fst q := by
  simp

-- A section of both projections includes the center into every disk.
example [ChosenPullbacksAlong (BinaryFan.mk (𝟙 X) (𝟙 X)).fst] [ChosenPullbacksAlong D.fst]
    (r : BinaryFan.mk (𝟙 X) (𝟙 X) ⟶ D) (S : Over X) :
    ((diskMap r).app S).left ≫ ChosenPullbacksAlong.snd S.hom D.fst =
      ChosenPullbacksAlong.snd S.hom (BinaryFan.mk (𝟙 X) (𝟙 X)).fst ≫ r.hom :=
  diskMap_app_left_snd r S

end Disk

section Jet

variable {C : Type u} [Category.{v} C] {X : C} {D E F : BinaryFan X X}
variable [ChosenPullbacksAlong D.fst] [ExponentiableMorphism D.fst] [ChosenPullbacksAlong D.snd]
variable [ChosenPullbacksAlong E.fst] [ExponentiableMorphism E.fst] [ChosenPullbacksAlong E.snd]
variable [ChosenPullbacksAlong F.fst] [ExponentiableMorphism F.fst] [ChosenPullbacksAlong F.snd]

example (S G : Over X) (j : S ⟶ (jetBundle D).obj G) :
    (diskJetAdjunction D).homEquiv S G (((diskJetAdjunction D).homEquiv S G).symm j) = j :=
  Equiv.apply_symm_apply _ _

example (f : D ⟶ E) {S G : Over X} (j : S ⟶ (jetBundle E).obj G) :
    ((diskJetAdjunction D).homEquiv S G).symm (j ≫ (jetMap f).app G) =
      (diskMap f).app S ≫ ((diskJetAdjunction E).homEquiv S G).symm j :=
  jetMap_uncurry f j

example (f : D ⟶ E) (g : E ⟶ F) : jetMap (f ≫ g) = jetMap g ≫ jetMap f :=
  jetMap_comp f g

example : jetMap (𝟙 D) = 𝟙 (jetBundle D) := jetMap_id

example (e : D ≅ E) : jetMap e.hom ≫ jetMap e.inv = 𝟙 (jetBundle E) := by
  rw [← jetIso_hom, ← jetIso_inv, Iso.hom_inv_id]

-- Two independent families of choices for one fan give inverse jet comparisons.
example (p q : ChosenPullbacksAlong D.fst) (r s : ChosenPullbacksAlong D.snd)
    (ep : @ExponentiableMorphism C _ D.pt X D.fst p)
    (eq : @ExponentiableMorphism C _ D.pt X D.fst q) :
    (@jetIso C _ X D D p ep r q eq s (Iso.refl D)).inv ≫
        (@jetIso C _ X D D p ep r q eq s (Iso.refl D)).hom = 𝟙 _ :=
  (@jetIso C _ X D D p ep r q eq s (Iso.refl D)).inv_hom_id

example {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G) {S T : Over X} (a : T ⟶ S) :
    a ≫ sectionTranspose D σ S = sectionTranspose D σ T :=
  sectionTranspose_naturality σ a

example {G G' : Over X} (σ : Over.mk (𝟙 X) ⟶ G) (g : G ⟶ G') (S : Over X) :
    sectionTranspose D (σ ≫ g) S = sectionTranspose D σ S ≫ (jetBundle D).map g :=
  sectionTranspose_comp σ g S

example {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G) (S : Over X) :
    ((diskJetAdjunction D).homEquiv S G).symm (sectionTranspose D σ S) =
      Over.homMk ((diskBundle D).obj S).hom (Category.comp_id _) ≫ σ :=
  homEquiv_symm_sectionTranspose σ S

-- Restricting the transpose of a section to the center of the fan.
example [ChosenPullbacksAlong (BinaryFan.mk (𝟙 X) (𝟙 X)).fst]
    [ExponentiableMorphism (BinaryFan.mk (𝟙 X) (𝟙 X)).fst]
    [ChosenPullbacksAlong (BinaryFan.mk (𝟙 X) (𝟙 X)).snd] (r : BinaryFan.mk (𝟙 X) (𝟙 X) ⟶ D)
    {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G) (S : Over X) :
    sectionTranspose D σ S ≫ (jetMap r).app G =
      sectionTranspose (BinaryFan.mk (𝟙 X) (𝟙 X)) σ S :=
  sectionTranspose_jetMap r σ S

end Jet

section Types

/-- The fan `Bool ← Bool × Bool → Bool` by the two projections. -/
abbrev pairFan : BinaryFan (Bool : Type) Bool :=
  BinaryFan.mk (↾Prod.fst) (↾Prod.snd)

/-- Limit-chosen pullbacks along the first projection of `pairFan`. -/
@[instance_reducible]
def pairFstPullbacks : ChosenPullbacksAlong pairFan.fst :=
  ChosenPullbacksAlong.ofHasPullbacksAlong _

attribute [local instance] pairFstPullbacks

-- The point `(true, (true, false))` of the disk at `Bool` lies over `false`, the second
-- coordinate given by the second projection.
example :
    ChosenPullbacksAlong.lift (f := (Over.mk (𝟙 (Bool : Type))).hom) (g := pairFan.fst)
        (↾(fun _ : Unit => true)) (↾(fun _ : Unit => (true, false))) rfl ≫
        ((diskBundle pairFan).obj (Over.mk (𝟙 (Bool : Type)))).hom =
      ↾(fun _ : Unit => false) := by
  rw [show ((diskBundle pairFan).obj (Over.mk (𝟙 (Bool : Type)))).hom =
      ChosenPullbacksAlong.snd (Over.mk (𝟙 (Bool : Type))).hom pairFan.fst ≫ pairFan.snd from
        rfl]
  simp only [ChosenPullbacksAlong.lift_snd_assoc]
  rfl

end Types

end MathlibExtTest.CategoryTheory.LocallyCartesianClosed.DiskJetFanTests
