/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartMorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Pullbacks of internal Lie–Rinehart algebras over fixed scalars

For a cospan over a fixed scalar map, suppose a cone of internal modules is a pullback on
ambient carriers. Its bracket projects to the two brackets, and its anchor is their common
anchor on matching sections. These operations make the cone a pullback of internal
Lie–Rinehart algebras.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.LieRinehartObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [RingObj R] [CommRingObj A] {i : R ⟶ A} [IsRingHom i]
  {L M N : LieRinehartObjCat i} {f : L ⟶ N} {g : M ⟶ N} {P : ModuleObjCat A}
  (p : P ⟶ L.carrier) (q : P ⟶ M.carrier)
  (h : IsPullback p.hom q.hom f.linear.hom g.linear.hom)

/-- The bracket on the carrier pullback is the unique lift of the two projected brackets. -/
def pullbackBracket : P.X ⊗ P.X ⟶ P.X := by
  refine h.lift ((p.hom ⊗ₘ p.hom) ≫ L.bracket) ((q.hom ⊗ₘ q.hom) ≫ M.bracket) ?_
  simp only [Category.assoc, f.map_bracket, g.map_bracket]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, h.w]

/-- The bracket of generalized sections projects to the bracket of their first projections. -/
@[reassoc] theorem pullbackBracket_fst {T : C} (x y : T ⟶ P.X) :
    lift x y ≫ pullbackBracket p q h ≫ p.hom =
      lift (x ≫ p.hom) (y ≫ p.hom) ≫ L.bracket := by
  simp only [pullbackBracket, IsPullback.lift_fst, lift_map_assoc]

/-- The bracket of generalized sections projects to the bracket of their second projections. -/
@[reassoc] theorem pullbackBracket_snd {T : C} (x y : T ⟶ P.X) :
    lift x y ≫ pullbackBracket p q h ≫ q.hom =
      lift (x ≫ q.hom) (y ≫ q.hom) ≫ M.bracket := by
  simp only [pullbackBracket, IsPullback.lift_snd, lift_map_assoc]

include h in
/-- On matching generalized sections, the anchors of the two projections agree on each function. -/
theorem pullback_anchor_agrees {T : C} (x : T ⟶ P.X) (a : T ⟶ A) :
    lift (x ≫ p.hom) a ≫ L.anchor = lift (x ≫ q.hom) a ≫ M.anchor := by
  rw [Hom.map_anchor_apply f, Hom.map_anchor_apply g, Category.assoc, Category.assoc, h.w]

/-- Equip the carrier pullback with its projected bracket and the anchor from the first
projection. The morphism squares of the cospan imply that the second anchor gives the same map. -/
def ofCarrierPullback : LieRinehartObjCat i where
  carrier := P
  bracket := pullbackBracket p q h
  anchor := (p.hom ⊗ₘ 𝟙 A) ≫ L.anchor
  laws := by
    have ap {T : C} (x : T ⟶ P.X) (a : T ⟶ A) :
        lift x a ≫ (p.hom ⊗ₘ 𝟙 A) ≫ L.anchor = lift (x ≫ p.hom) a ≫ L.anchor := by
      rw [lift_map_assoc, Category.comp_id]
    have aq {T : C} (x : T ⟶ P.X) (a : T ⟶ A) :
        lift x a ≫ (p.hom ⊗ₘ 𝟙 A) ≫ L.anchor = lift (x ≫ q.hom) a ≫ M.anchor :=
      (ap x a).trans (pullback_anchor_agrees p q h x a)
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
    · apply h.hom_ext
      · simpa only [Category.assoc, pullbackBracket_fst, AddMonObj.add_comp] using
          L.laws.add_lie (x ≫ p.hom) (y ≫ p.hom) (z ≫ p.hom)
      · simpa only [Category.assoc, pullbackBracket_snd, AddMonObj.add_comp] using
          M.laws.add_lie (x ≫ q.hom) (y ≫ q.hom) (z ≫ q.hom)
    · apply h.hom_ext
      · simpa only [Category.assoc, pullbackBracket_fst, AddMonObj.add_comp] using
          L.laws.lie_add (x ≫ p.hom) (y ≫ p.hom) (z ≫ p.hom)
      · simpa only [Category.assoc, pullbackBracket_snd, AddMonObj.add_comp] using
          M.laws.lie_add (x ≫ q.hom) (y ≫ q.hom) (z ≫ q.hom)
    · apply h.hom_ext
      · simpa only [Category.assoc, pullbackBracket_fst, AddMonObj.zero_comp] using
          L.laws.lie_self (x ≫ p.hom)
      · simpa only [Category.assoc, pullbackBracket_snd, AddMonObj.zero_comp] using
          M.laws.lie_self (x ≫ q.hom)
    · apply h.hom_ext
      · simpa only [Category.assoc, pullbackBracket_fst, AddMonObj.add_comp] using
          L.laws.leibniz_lie (x ≫ p.hom) (y ≫ p.hom) (z ≫ p.hom)
      · simpa only [Category.assoc, pullbackBracket_snd, AddMonObj.add_comp] using
          M.laws.leibniz_lie (x ≫ q.hom) (y ≫ q.hom) (z ≫ q.hom)
    · simpa only [ap, AddMonObj.add_comp] using L.laws.anchor_add_left (x ≫ p.hom) (y ≫ p.hom) a
    · simpa only [ap] using L.laws.anchor_add_right (x ≫ p.hom) a b
    · simpa only [ap, Category.assoc, pullbackBracket_fst] using
        L.laws.anchor_leibniz_lie (x ≫ p.hom) (y ≫ p.hom) a
    · simpa only [ap, IsModHom.map_smul] using L.laws.anchor_smul_left a b (x ≫ p.hom)
    · simpa only [ap] using L.laws.anchor_mul (x ≫ p.hom) a b
    · apply h.hom_ext
      · simpa only [Category.assoc, AddMonObj.add_comp, IsModHom.map_smul,
          pullbackBracket_fst, ap] using L.laws.lie_smul (x ≫ p.hom) (y ≫ p.hom) a
      · simpa only [Category.assoc, AddMonObj.add_comp, IsModHom.map_smul,
          pullbackBracket_snd, aq] using M.laws.lie_smul (x ≫ q.hom) (y ≫ q.hom) a
    · simpa only [ap] using L.laws.anchor_algebraMap (x ≫ p.hom) r

/-- The first pullback projection has linear map `p` and preserves the bracket and anchor. -/
def pullbackFst : ofCarrierPullback p q h ⟶ L :=
  Hom.ofPointLaws p (fun _ x y ↦ pullbackBracket_fst p q h x y)
    (fun T x a ↦ by
      change T ⟶ P.X at x
      change lift x a ≫ (p.hom ⊗ₘ 𝟙 A) ≫ L.anchor = lift (x ≫ p.hom) a ≫ L.anchor
      rw [lift_map_assoc, Category.comp_id])

/-- The second pullback projection has linear map `q` and preserves the bracket and anchor. -/
def pullbackSnd : ofCarrierPullback p q h ⟶ M :=
  Hom.ofPointLaws q (fun _ x y ↦ pullbackBracket_snd p q h x y)
    (fun T x a ↦ by
      change T ⟶ P.X at x
      change lift x a ≫ (p.hom ⊗ₘ 𝟙 A) ≫ L.anchor = lift (x ≫ q.hom) a ≫ M.anchor
      rw [lift_map_assoc, Category.comp_id]
      exact pullback_anchor_agrees p q h x a)

@[simp]
theorem pullbackFst_linear : (pullbackFst p q h).linear = p := rfl

@[simp]
theorem pullbackSnd_linear : (pullbackSnd p q h).linear = q := rfl

/-- The Lie–Rinehart lift of a matching pair of morphisms is the given ambient pullback lift. -/
def pullbackLift {K : LieRinehartObjCat i} (a : K ⟶ L) (b : K ⟶ M)
    (w : a ≫ f = b ≫ g) : K ⟶ ofCarrierPullback p q h := by
  let k := h.lift a.linear.hom b.linear.hom (congrArg (fun x ↦ x.linear.hom) w)
  have kp : k ≫ p.hom = a.linear.hom := h.lift_fst ..
  have kq : k ≫ q.hom = b.linear.hom := h.lift_snd ..
  let kLin : K.carrier ⟶ P := ModuleObjCat.Hom.ofPointLaws k
    (fun x y ↦ by
      apply h.hom_ext
      · simp only [Category.assoc, AddMonObj.add_comp, kp]
      · simp only [Category.assoc, AddMonObj.add_comp, kq])
    (fun r x ↦ by
      apply h.hom_ext
      · simp only [Category.assoc, IsModHom.map_smul, kp]
      · simp only [Category.assoc, IsModHom.map_smul, kq])
  refine Hom.ofPointLaws kLin (fun T x y ↦ ?_) (fun T x c ↦ ?_)
  · change lift x y ≫ K.bracket ≫ k = lift (x ≫ k) (y ≫ k) ≫ pullbackBracket p q h
    apply h.hom_ext
    · simpa only [Category.assoc, kp, pullbackBracket_fst] using a.map_bracket_apply x y
    · simpa only [Category.assoc, kq, pullbackBracket_snd] using b.map_bracket_apply x y
  · change lift x c ≫ K.anchor = lift (x ≫ k) c ≫ (p.hom ⊗ₘ 𝟙 A) ≫ L.anchor
    simpa only [lift_map_assoc, Category.assoc, kp, Category.comp_id] using a.map_anchor_apply x c

/-- The ambient map of the lift is the one supplied by the carrier pullback. -/
@[simp]
theorem pullbackLift_hom {K : LieRinehartObjCat i} (a : K ⟶ L) (b : K ⟶ M)
    (w : a ≫ f = b ≫ g) :
    (pullbackLift p q h a b w).linear.hom =
      h.lift a.linear.hom b.linear.hom (congrArg (fun x ↦ x.linear.hom) w) := rfl

/-- The projections form a pullback in the category of internal Lie–Rinehart algebras. -/
theorem isPullback_ofCarrierPullback : IsPullback (pullbackFst p q h) (pullbackSnd p q h) f g := by
  have w : pullbackFst p q h ≫ f = pullbackSnd p q h ≫ g := hom_ext h.w
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ w) ?_
  apply PullbackCone.IsLimit.mk w (fun s ↦ pullbackLift p q h s.fst s.snd s.condition)
  · intro s
    apply hom_ext
    exact h.lift_fst ..
  · intro s
    apply hom_ext
    exact h.lift_snd ..
  · intro s k h₁ h₂
    apply hom_ext
    apply h.hom_ext
    · exact (congrArg (fun x ↦ x.linear.hom) h₁).trans (h.lift_fst ..).symm
    · exact (congrArg (fun x ↦ x.linear.hom) h₂).trans (h.lift_snd ..).symm

end CategoryTheory.LieRinehartObjCat
