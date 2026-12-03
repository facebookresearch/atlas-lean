/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
-- Adapted from SyntheticGeometry; duplicate product and equalizer constructions omitted.
/-
Adapted from
`SyntheticGeometry/CategoryTheory/Yoneda/GeneralizedElements.lean`
(Apache License 2.0).
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Generalized elements with a prescribed restriction

A morphism into a pullback is a compatible pair of morphisms into its two factors.
Fixing its restriction along an arbitrary morphism gives the compatible pair of
restricted morphisms. The analogous equalizer interface fixes the restriction of
an ambient morphism satisfying the equalizer equation.

Only the particular pullback or equalizer is required. The restriction map need
not be monic. Mathlib's `CartesianMonoidalCategory.homEquivToProd` and
`Fork.IsLimit.homIso` already give the unbased product and equalizer interfaces.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- A generalized element of a pullback is a compatible pair of generalized elements. -/
def homPullbackEquiv (W : C) {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] :
    (W ⟶ pullback f g) ≃
      {q : (W ⟶ X) × (W ⟶ Y) // q.1 ≫ f = q.2 ≫ g} where
  toFun h := ⟨(h ≫ pullback.fst f g, h ≫ pullback.snd f g), by
    simpa only [Category.assoc] using
      congrArg (fun k ↦ h ≫ k) (pullback.condition :
        pullback.fst f g ≫ f = pullback.snd f g ≫ g)⟩
  invFun q := pullback.lift q.1.1 q.1.2 q.2
  left_inv h := pullback.hom_ext
    (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)
  right_inv q := Subtype.ext <| Prod.ext
    (pullback.lift_fst q.1.1 q.1.2 q.2)
    (pullback.lift_snd q.1.1 q.1.2 q.2)

/-- The forward equivalence takes the two pullback projections. -/
@[simp]
theorem homPullbackEquiv_apply_val (W : C) {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] (h : W ⟶ pullback f g) :
    (homPullbackEquiv W f g h).1 =
      (h ≫ pullback.fst f g, h ≫ pullback.snd f g) := rfl

/-- Restricting a generalized pullback element gives the compatible pair of restricted
elements of its factors, with the original restriction map retained as data. -/
def basedHomPullbackEquiv {W₀ W X Y Z : C} (i : W₀ ⟶ W)
    (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] (p : W₀ ⟶ pullback f g) :
    {h : W ⟶ pullback f g // i ≫ h = p} ≃
      {q : {a : W ⟶ X // i ≫ a = p ≫ pullback.fst f g} ×
          {b : W ⟶ Y // i ≫ b = p ≫ pullback.snd f g} //
        q.1.1 ≫ f = q.2.1 ≫ g} where
  toFun h := ⟨
    (⟨h.1 ≫ pullback.fst f g, by rw [← Category.assoc, h.2]⟩,
      ⟨h.1 ≫ pullback.snd f g, by rw [← Category.assoc, h.2]⟩),
    by
      simpa only [Category.assoc] using
        congrArg (fun k ↦ h.1 ≫ k) (pullback.condition :
          pullback.fst f g ≫ f = pullback.snd f g ≫ g)⟩
  invFun q := ⟨pullback.lift q.1.1.1 q.1.2.1 q.2, by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      exact q.1.1.2
    · rw [Category.assoc, pullback.lift_snd]
      exact q.1.2.2⟩
  left_inv h := Subtype.ext <| pullback.hom_ext
    (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)
  right_inv q := Subtype.ext <| Prod.ext
    (Subtype.ext (pullback.lift_fst _ _ _))
    (Subtype.ext (pullback.lift_snd _ _ _))

/-- Restricting an equalizer element gives a restricted ambient element satisfying the
equalizer equation. -/
def basedHomEqualizerEquiv {W₀ W X Y : C} (i : W₀ ⟶ W)
    (f g : X ⟶ Y) [HasEqualizer f g] (p : W₀ ⟶ equalizer f g) :
    {h : W ⟶ equalizer f g // i ≫ h = p} ≃
      {a : {h : W ⟶ X // i ≫ h = p ≫ equalizer.ι f g} //
        a.1 ≫ f = a.1 ≫ g} where
  toFun h := ⟨⟨h.1 ≫ equalizer.ι f g, by rw [← Category.assoc, h.2]⟩, by
    simpa only [Category.assoc] using
      congrArg (fun k ↦ h.1 ≫ k) (equalizer.condition f g)⟩
  invFun a := ⟨equalizer.lift a.1.1 a.2, by
    apply equalizer.hom_ext
    rw [Category.assoc, equalizer.lift_ι]
    exact a.1.2⟩
  left_inv h := Subtype.ext <| equalizer.hom_ext (equalizer.lift_ι _ _)
  right_inv a := Subtype.ext <| Subtype.ext (equalizer.lift_ι _ _)

end CategoryTheory.Limits
