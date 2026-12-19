/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartMorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Equalizers of internal Lie–Rinehart algebras over fixed scalars

Given an ambient equalizer with an internal linear inclusion, the bracket on the source
restricts because both parallel maps preserve it. The anchor is the source anchor along
the inclusion. With these operations, the equalizer fork is limiting in the category of
internal Lie–Rinehart algebras.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.LieRinehartObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [RingObj R] [CommRingObj A] {i : R ⟶ A} [IsRingHom i]
  {L M : LieRinehartObjCat i} {f g : L ⟶ M} {E : ModuleObjCat A}
  (j : E ⟶ L.carrier) (w : j.hom ≫ f.linear.hom = j.hom ≫ g.linear.hom)
  (h : IsLimit (Fork.ofι j.hom w))

include h in
/-- Two carrier maps into the equalizer agree if their composites with the inclusion agree. -/
theorem carrierEqualizer_hom_ext {T : C} {k l : T ⟶ E.X}
    (he : k ≫ j.hom = l ≫ j.hom) : k = l :=
  Fork.IsLimit.hom_ext h he

/-- The bracket on the equalizer carrier is the restriction of the source bracket. -/
def equalizerBracket : E.X ⊗ E.X ⟶ E.X := by
  refine Fork.IsLimit.lift h ((j.hom ⊗ₘ j.hom) ≫ L.bracket) ?_
  simp only [Category.assoc, f.map_bracket, g.map_bracket]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, w]

/-- The bracket commutes with inclusion into the source. -/
@[reassoc]
theorem equalizerBracket_ι :
    equalizerBracket j w h ≫ j.hom = (j.hom ⊗ₘ j.hom) ≫ L.bracket :=
  Fork.IsLimit.lift_ι' h _ _

/-- The bracket of generalized sections includes as the bracket of their images. -/
@[reassoc]
theorem equalizerBracket_apply_ι {T : C} (x y : T ⟶ E.X) :
    lift x y ≫ equalizerBracket j w h ≫ j.hom =
      lift (x ≫ j.hom) (y ≫ j.hom) ≫ L.bracket := by
  rw [equalizerBracket_ι, lift_map_assoc]

/-- The supplied equalizer carrier with its restricted bracket and anchor. -/
def ofCarrierEqualizer : LieRinehartObjCat i where
  carrier := E
  bracket := equalizerBracket j w h
  anchor := (j.hom ⊗ₘ 𝟙 A) ≫ L.anchor
  laws := by
    have ap {T : C} (x : T ⟶ E.X) (a : T ⟶ A) :
        lift x a ≫ (j.hom ⊗ₘ 𝟙 A) ≫ L.anchor = lift (x ≫ j.hom) a ≫ L.anchor := by
      rw [lift_map_assoc, Category.comp_id]
    refine
      { add_lie := fun x y z ↦ ?_
        lie_add := fun x y z ↦ ?_
        lie_self := fun x ↦ ?_
        leibniz_lie := fun x y z ↦ ?_
        anchor_add_left := fun x y a ↦ ?_
        anchor_add_right := fun x a b ↦ ?_
        anchor_leibniz_lie := fun x y a ↦ ?_
        anchor_smul_left := fun a b x ↦ ?_
        anchor_mul := fun x a b ↦ ?_
        lie_smul := fun x y a ↦ ?_
        anchor_algebraMap := fun x r ↦ ?_ }
    · apply carrierEqualizer_hom_ext j w h
      simpa only [Category.assoc, equalizerBracket_apply_ι, AddMonObj.add_comp] using
        L.laws.add_lie (x ≫ j.hom) (y ≫ j.hom) (z ≫ j.hom)
    · apply carrierEqualizer_hom_ext j w h
      simpa only [Category.assoc, equalizerBracket_apply_ι, AddMonObj.add_comp] using
        L.laws.lie_add (x ≫ j.hom) (y ≫ j.hom) (z ≫ j.hom)
    · apply carrierEqualizer_hom_ext j w h
      simpa only [Category.assoc, equalizerBracket_apply_ι, AddMonObj.zero_comp] using
        L.laws.lie_self (x ≫ j.hom)
    · apply carrierEqualizer_hom_ext j w h
      simpa only [Category.assoc, equalizerBracket_apply_ι, AddMonObj.add_comp] using
        L.laws.leibniz_lie (x ≫ j.hom) (y ≫ j.hom) (z ≫ j.hom)
    · simpa only [ap, AddMonObj.add_comp] using L.laws.anchor_add_left (x ≫ j.hom) (y ≫ j.hom) a
    · simpa only [ap] using L.laws.anchor_add_right (x ≫ j.hom) a b
    · simpa only [ap, Category.assoc, equalizerBracket_apply_ι] using
        L.laws.anchor_leibniz_lie (x ≫ j.hom) (y ≫ j.hom) a
    · simpa only [ap, IsModHom.map_smul] using L.laws.anchor_smul_left a b (x ≫ j.hom)
    · simpa only [ap] using L.laws.anchor_mul (x ≫ j.hom) a b
    · apply carrierEqualizer_hom_ext j w h
      simpa only [Category.assoc, AddMonObj.add_comp, IsModHom.map_smul,
        equalizerBracket_apply_ι, ap] using L.laws.lie_smul (x ≫ j.hom) (y ≫ j.hom) a
    · simpa only [ap] using L.laws.anchor_algebraMap (x ≫ j.hom) r

/-- The ambient anchor is literally the source anchor precomposed with the inclusion on sections. -/
theorem ofCarrierEqualizer_anchor :
    (ofCarrierEqualizer j w h).anchor = (j.hom ⊗ₘ 𝟙 A) ≫ L.anchor := rfl

/-- The equalizer inclusion preserves the bracket and anchor over the fixed scalars. -/
def equalizerι : ofCarrierEqualizer j w h ⟶ L where
  linear := j
  map_bracket := equalizerBracket_ι j w h
  map_anchor := rfl

@[simp]
theorem equalizerι_linear : (equalizerι j w h).linear = j := rfl

/-- The lift of an equalizing morphism restricts its underlying map along the carrier equalizer. -/
def equalizerLift {K : LieRinehartObjCat i} (a : K ⟶ L) (wa : a ≫ f = a ≫ g) :
    K ⟶ ofCarrierEqualizer j w h := by
  let k := Fork.IsLimit.lift h a.linear.hom (congrArg (fun x ↦ x.linear.hom) wa)
  have kj : k ≫ j.hom = a.linear.hom := Fork.IsLimit.lift_ι' h _ _
  let kLin : K.carrier ⟶ E := ModuleObjCat.Hom.ofPointLaws k
    (fun x y ↦ by
      apply carrierEqualizer_hom_ext j w h
      simp only [Category.assoc, AddMonObj.add_comp, kj])
    (fun r x ↦ by
      apply carrierEqualizer_hom_ext j w h
      simp only [Category.assoc, IsModHom.map_smul, kj])
  refine Hom.ofPointLaws kLin (fun _ x y ↦ ?_) (fun _ x b ↦ ?_)
  · change lift x y ≫ K.bracket ≫ k = lift (x ≫ k) (y ≫ k) ≫ equalizerBracket j w h
    apply carrierEqualizer_hom_ext j w h
    simpa only [Category.assoc, kj, equalizerBracket_apply_ι] using a.map_bracket_apply x y
  · change lift x b ≫ K.anchor = lift (x ≫ k) b ≫ (j.hom ⊗ₘ 𝟙 A) ≫ L.anchor
    simpa only [lift_map_assoc, Category.assoc, kj, Category.comp_id] using a.map_anchor_apply x b

/-- The lift has exactly the carrier equalizer map as its underlying morphism. -/
@[simp]
theorem equalizerLift_hom {K : LieRinehartObjCat i} (a : K ⟶ L) (wa : a ≫ f = a ≫ g) :
    (equalizerLift j w h a wa).linear.hom =
      Fork.IsLimit.lift h a.linear.hom (congrArg (fun x ↦ x.linear.hom) wa) := rfl

/-- The fork over the original parallel pair with underlying inclusion `j`. -/
def carrierEqualizerFork : Fork f g := Fork.ofι (equalizerι j w h) (hom_ext w)

/-- The fork on the carrier equalizer is limiting among internal Lie–Rinehart algebras. -/
def isLimit_carrierEqualizerFork : IsLimit (carrierEqualizerFork j w h) := by
  refine Fork.IsLimit.mk _ (fun s ↦ equalizerLift j w h s.ι s.condition) ?_ ?_
  · intro s
    apply hom_ext
    exact Fork.IsLimit.lift_ι' h _ _
  · intro s k hk
    apply hom_ext
    apply carrierEqualizer_hom_ext j w h
    exact (congrArg (fun x ↦ x.linear.hom) hk).trans (Fork.IsLimit.lift_ι' h _ _).symm

end CategoryTheory.LieRinehartObjCat
