/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndMonoidal

/-!
# Raw composition on endomorphisms of an idempotent 1-cell

For a 1-cell `f` with a specified equality `f ≫ f = f`, the actual composition
pseudofunctor restricts to a monoidal functor on `EndMonoidal f × EndMonoidal f`.
Only its target is transported along this equality. Its objects, morphisms,
unit comparison, and tensor comparison retain the original composition data.

This is the raw composition in the repository's chronological argument order,
needed for the comparison with Cheng–Gurski, *The periodic table of
n-categories for low dimensions II: degenerate tricategories*,
arXiv:0706.2307v1, Theorem 2.1, second bullet (printed p.20). In a doubly
degenerate tricategory the equality follows from uniqueness of 1-cells.
The object readback fixes the order as `(X, Y) ↦ X ⊗ₜ Y`; conversions to the
source's displayed argument order must retain their factor reversal.
The construction needs only `TricategoryStruct`, so it also applies to the
structural projection of the source algebraic tricategory with its full weak
unit functors. It does not identify the raw operation with the normalized
multiplication used in Theorem 2.8; see the source's discussion on pp.18–20.
The chosen dual pairs, their naturality diagrams, and the higher coherence
axioms are additional data beyond this restriction.
-/

@[expose] public section

namespace CategoryTheory.TricategoryStruct

open Bicategory MonoidalCategory

universe x w v u wC vC uC vD uD

section TargetTransport

variable {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Category.{vD} D] {p q : C}

private def rebaseEndFunctor (h : p = q) (F : D ⥤ EndMonoidal p) :
    D ⥤ EndMonoidal q :=
  Eq.rec (motive := fun q _ => D ⥤ EndMonoidal q) F h

private theorem rebaseEndFunctor_obj (h : p = q) (F : D ⥤ EndMonoidal p) (X : D) :
    (rebaseEndFunctor h F).obj X = h ▸ F.obj X := by
  cases h
  rfl

private theorem rebaseEndFunctor_obj_heq (h : p = q) (F : D ⥤ EndMonoidal p) (X : D) :
    HEq ((rebaseEndFunctor h F).obj X) (F.obj X) := by
  cases h
  rfl

private theorem rebaseEndFunctor_map_heq (h : p = q) (F : D ⥤ EndMonoidal p)
    {X Y : D} (s : X ⟶ Y) : HEq ((rebaseEndFunctor h F).map s) (F.map s) := by
  cases h
  rfl

variable [MonoidalCategory D]

private def rebaseEndCoreMonoidal (h : p = q) {F : D ⥤ EndMonoidal p}
    (S : F.CoreMonoidal) : (rebaseEndFunctor h F).CoreMonoidal :=
  Eq.rec (motive := fun q e =>
    (Eq.rec (motive := fun q _ => D ⥤ EndMonoidal q) F e : D ⥤ EndMonoidal q).CoreMonoidal) S h

private theorem rebaseEndCoreMonoidal_unit_heq (h : p = q) {F : D ⥤ EndMonoidal p}
    (S : F.CoreMonoidal) : HEq (rebaseEndCoreMonoidal h S).εIso.hom S.εIso.hom := by
  cases h
  rfl

private theorem rebaseEndCoreMonoidal_tensor_heq (h : p = q) {F : D ⥤ EndMonoidal p}
    (S : F.CoreMonoidal) (X Y : D) :
    HEq ((rebaseEndCoreMonoidal h S).μIso X Y).hom (S.μIso X Y).hom := by
  cases h
  rfl

end TargetTransport

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]
  {a : B} (f : a ⟶ a) (h : f ≫ f = f)

/-- The actual raw composition functor, with its target transported only along `h`. -/
def rawCompositionFunctor : EndMonoidal f × EndMonoidal f ⥤ EndMonoidal f :=
  Eq.rec (motive := fun q _ => EndMonoidal f × EndMonoidal f ⥤ EndMonoidal q)
    (comp'.toPrelaxFunctor.mapFunctor (f, f) (f, f)) h

/-- The original unit and tensor comparison Isos, transported along the same target equality. -/
def rawCompositionCoreMonoidal : (rawCompositionFunctor f h).CoreMonoidal :=
  Eq.rec (motive := fun q e =>
    (Eq.rec (motive := fun q _ => EndMonoidal f × EndMonoidal f ⥤ EndMonoidal q)
      (comp'.toPrelaxFunctor.mapFunctor (f, f) (f, f)) e :
      EndMonoidal f × EndMonoidal f ⥤ EndMonoidal q).CoreMonoidal)
    (Pseudofunctor.endMapCoreMonoidal comp' (f, f)) h

/-- Raw composition is monoidal for the canonical bicategorical endomorphism structures. -/
instance rawCompositionFunctorMonoidal : (rawCompositionFunctor f h).Monoidal :=
  (rawCompositionCoreMonoidal f h).toMonoidal

/-- On objects, raw composition is the original horizontal composition, with the stated cast. -/
@[simp] theorem rawCompositionFunctor_obj (X Y : EndMonoidal f) :
    (rawCompositionFunctor f h).obj (X, Y) = h ▸ (X ⊗ₜ Y) :=
  rebaseEndFunctor_obj h _ (X, Y)

/-- The object readback without hiding its dependent target behind a chosen equivalence. -/
theorem rawCompositionFunctor_obj_heq (X Y : EndMonoidal f) :
    HEq ((rawCompositionFunctor f h).obj (X, Y)) (X ⊗ₜ Y) :=
  rebaseEndFunctor_obj_heq h _ (X, Y)

/-- Raw composition maps 3-cells by the original composition pseudofunctor. -/
theorem rawCompositionFunctor_map_heq {X X' Y Y' : EndMonoidal f}
    (s : X ⟶ X') (t : Y ⟶ Y') :
    HEq ((rawCompositionFunctor f h).map (X := (X, Y)) (Y := (X', Y')) (s, t))
      ((comp' (B := B) (a := a) (b := a) (c := a)).map₂
        (a := (f, f)) (b := (f, f)) (f := (X, Y)) (g := (X', Y')) (s, t)) :=
  rebaseEndFunctor_map_heq h _ (X := (X, Y)) (Y := (X', Y')) (s, t)

/-- The lax unit comparison is the actual inverse identity comparison of composition. -/
theorem rawCompositionFunctor_unit_heq :
    HEq (Functor.LaxMonoidal.ε (rawCompositionFunctor f h)) (comp'.mapId (f, f)).inv :=
  rebaseEndCoreMonoidal_unit_heq h (Pseudofunctor.endMapCoreMonoidal comp' (f, f))

/-- The lax tensor comparison retains the actual inverse compositor of raw composition. -/
theorem rawCompositionFunctor_tensor_heq (X Y X' Y' : EndMonoidal f) :
    HEq (Functor.LaxMonoidal.μ (rawCompositionFunctor f h) (X, Y) (X', Y'))
      ((comp' (B := B) (a := a) (b := a) (c := a)).mapComp
        (a := (f, f)) (b := (f, f)) (c := (f, f)) (X, Y) (X', Y')).inv :=
  rebaseEndCoreMonoidal_tensor_heq h
    (Pseudofunctor.endMapCoreMonoidal comp' (f, f)) (X, Y) (X', Y')

end CategoryTheory.TricategoryStruct
