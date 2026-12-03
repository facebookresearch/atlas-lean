/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
/-
Adapted from
`SyntheticGeometry/DifferentialCohesive/RelativeAdjunction.lean`
in SyntheticGeometry (Apache License 2.0). Original author: @toskua.
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Reflecting isomorphisms from a chosen pullback

If base change along `f` reflects isomorphisms in slice categories, invertibility of the first
projection of any supplied pullback square implies invertibility of the opposite map `g`.
Only pullbacks along `f` are required to form that base-change functor. The comparison with its
selected pullback uses the caller's original square.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] {P X Y Z : C}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- A pullback projection detects invertibility of the opposite map when the actual
base-change functor reflects isomorphisms. The supplied pullback may be any choice. -/
theorem IsPullback.isIso_right_of_reflectsIsomorphisms
    (h : IsPullback fst snd f g) [HasPullbacksAlong f]
    [(Over.pullback f).ReflectsIsomorphisms] [IsIso fst] : IsIso g := by
  let A : Over Z := Over.mk g
  let B : Over Z := Over.mk (𝟙 Z)
  let m : A ⟶ B := Over.homMk g
  let F := Over.pullback f
  have hsource : IsIso (pullback.snd g f) := by
    rw [← h.flip.isoPullback_inv_snd]
    infer_instance
  have htarget : IsIso (pullback.snd (𝟙 Z) f) :=
    (IsPullback.of_hasPullback (𝟙 Z) f).isIso_snd_of_isIso
  have hsource' : IsIso (F.obj A).hom := by
    dsimp [F, A]
    exact hsource
  have htarget' : IsIso (F.obj B).hom := by
    dsimp [F, B]
    exact htarget
  have hmapleft : IsIso (F.map m).left :=
    @IsIso.of_isIso_fac_right _ _ _ _ _
      (f := (F.obj B).hom) (g := (F.map m).left) (h := (F.obj A).hom)
      htarget' hsource' (Over.w (F.map m))
  have : IsIso ((Over.forget X).map (F.map m)) := by
    simpa only [Over.forget_map] using hmapleft
  have : IsIso (F.map m) := isIso_of_reflects_iso (F.map m) (Over.forget X)
  have : IsIso m := isIso_of_reflects_iso m F
  exact (Over.forget Z).map_isIso m

end CategoryTheory
