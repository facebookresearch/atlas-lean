/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Lax
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Ordinary Eilenberg–Moore semantics

The monadic doctrine uses the native bicategory of lax functors from the trivial
bicategory to `Cat`, with lax transformations and modifications. Evaluation gives
ordinary monads and carrier-changing comparisons, and their action on native
Eilenberg–Moore algebras. This module does not construct a semantic pseudofunctor,
an indexed doctrine, or infinity-categorical coherence.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Bicategory

universe v u

namespace Monad.EMDoctrine

open scoped Lax.LaxTrans Lax.LaxTrans.LaxFunctor

-- Explicit carrier universes are independent; only the bundled functor type uses their maximum.
set_option linter.checkUnivs false in
/-- The native bicategory of lax functors from the trivial bicategory to `Cat.{v,u}`,
with lax transformations as arrows and modifications as 2-cells. -/
abbrev Object := LaxFunctor (LocallyDiscrete (Discrete PUnit.{1})) Cat.{v, u}

/-- The monadic doctrine uses Mathlib's functor-bicategory structure, including its
associators, unitors, exchange, pentagon, and triangle laws. -/
instance : Bicategory Object.{v, u} :=
  inferInstanceAs (Bicategory (LaxFunctor (LocallyDiscrete (Discrete PUnit.{1})) Cat.{v, u}))

namespace Object

/-- The carrier category is evaluation at the unique context. -/
abbrev carrier (X : Object.{v, u}) : Cat.{v, u} := X.obj ⟨⟨PUnit.unit⟩⟩

private theorem context_hom_eq
    (f g : (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})) ⟶ ⟨⟨PUnit.unit⟩⟩) :
    f = g := Discrete.ext (Subsingleton.elim _ _)

private theorem map₂_app (X : Object.{v, u})
    {f g : (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})) ⟶ ⟨⟨PUnit.unit⟩⟩}
    (η : f ⟶ g) (A : X.carrier) :
    (X.map₂ η).toNatTrans.app A = eqToHom (by rw [context_hom_eq f g]) := by
  obtain rfl : f = g := context_hom_eq _ _
  rw [Subsingleton.elim η (𝟙 f), X.map₂_id]
  simp

/-- Evaluation on the unique identity gives a monad with functor `X.map id`, unit
`X.mapId`, and multiplication `X.mapComp id id`. The monad laws are the evaluated
lax associator and unitor laws. -/
def monad (X : Object.{v, u}) : Monad X.carrier where
  toFunctor := (X.map (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))).toFunctor
  η := (X.mapId ⟨⟨PUnit.unit⟩⟩).toNatTrans
  μ := (X.mapComp (𝟙 _) (𝟙 _)).toNatTrans
  left_unit A := by
    rw [← X.map₂_rightUnitor_app, map₂_app]
    rfl
  right_unit A := by
    rw [← X.map₂_leftUnitor_app, map₂_app]
    rfl
  assoc A := by
    have h := X.map₂_associator_app
      (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) (𝟙 _) (𝟙 _) A
    rw [map₂_app] at h
    have hcomp : (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) ≫ (𝟙 _) =
        𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})) := context_hom_eq _ _
    rw [hcomp] at h
    simpa only [eqToHom_refl, Category.comp_id] using h

/-- A category and monad give a unit-indexed lax functor whose arrow map is `T`,
unity map is `η`, and composition map is `μ`; its 2-cells map to identities. -/
def ofMonad (C : Type u) [Category.{v} C] (T : Monad C) : Object.{v, u} where
  obj _ := Cat.of C
  map _ := T.toFunctor.toCatHom
  map₂ _ := 𝟙 _
  map₂_id _ := rfl
  map₂_comp _ _ := by simp
  mapId _ := T.η.toCatHom₂
  mapComp _ _ := T.μ.toCatHom₂
  mapComp_naturality_left := by intros; simp
  mapComp_naturality_right := by intros; simp
  map₂_associator := by
    intros
    apply Cat.Hom₂.ext
    ext A
    change T.map (T.μ.app A) ≫ T.μ.app A ≫ 𝟙 _ =
      𝟙 _ ≫ T.μ.app (T.obj A) ≫ T.μ.app A
    simpa only [Category.id_comp, Category.comp_id] using T.assoc A
  map₂_leftUnitor := by intros; apply Cat.Hom₂.ext; ext A; simp
  map₂_rightUnitor := by intros; apply Cat.Hom₂.ext; ext A; simp

/-- Evaluation of the unit-indexed lax functor constructed from `T` recovers `T`. -/
@[simp]
theorem ofMonad_monad (C : Type u) [Category.{v} C] (T : Monad C) :
    (ofMonad C T).monad = T := rfl

end Object

/-- A monadic doctrine arrow is a native lax transformation of unit-indexed lax functors. -/
abbrev OneCell (X Y : Object.{v, u}) := X ⟶ Y

namespace OneCell

/-- The carrier functor of a doctrine arrow is its component at the unique context. -/
abbrev carrier {X Y : Object.{v, u}} (M : OneCell X Y) : X.carrier ⥤ Y.carrier :=
  (M.app ⟨⟨PUnit.unit⟩⟩).toFunctor

/-- Evaluating lax naturality gives `λ : F ⋙ S ⟶ T ⋙ F`; evaluating transformation
unity and composition gives `η^S_(F A) ≫ λ_A = F(η^T_A)` and
`μ^S_(F A) ≫ λ_A = S(λ_A) ≫ λ_(T A) ≫ F(μ^T_A)`. -/
def baseChange {X Y : Object.{v, u}} (M : OneCell X Y) :
    EMBaseChange X.monad Y.monad (carrier M) where
  comparison :=
    (M.naturality (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))).toNatTrans
  unit_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans (M.naturality_id ⟨⟨PUnit.unit⟩⟩))
    exact h A
  multiplication_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans
      (M.naturality_comp (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) (𝟙 _)))
    exact h A

/-- A doctrine arrow acts on algebras by `(A,a) ↦ (F A,λ_A ≫ F(a))` and on
morphisms by their image under its carrier functor. -/
def lift {X Y : Object.{v, u}} (M : OneCell X Y) : X.monad.Algebra ⥤ Y.monad.Algebra :=
  (baseChange M).lift

/-- An ordinary monad comparison defines a native doctrine arrow between the two
unit-indexed lax functors. Its component is `F` and its naturality component is `λ`. -/
def ofBaseChange {C D : Type u} [Category.{v} C] [Category.{v} D]
    {T : Monad C} {S : Monad D} {F : C ⥤ D} (M : EMBaseChange T S F) :
    OneCell (Object.ofMonad C T) (Object.ofMonad D S) where
  app _ := F.toCatHom
  naturality _ := M.comparison.toCatHom₂
  naturality_naturality := by
    intros
    apply Cat.Hom₂.ext
    ext A
    exact (congrArg (fun q => M.comparison.app A ≫ q) (F.map_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality_id _ := by
    apply Cat.Hom₂.ext
    ext A
    change S.η.app (F.obj A) ≫ M.comparison.app A =
      𝟙 _ ≫ 𝟙 _ ≫ F.map (T.η.app A)
    simpa only [Category.id_comp] using M.unit_app A
  naturality_comp _ _ := by
    apply Cat.Hom₂.ext
    ext A
    change S.μ.app (F.obj A) ≫ M.comparison.app A =
      𝟙 _ ≫ S.map (M.comparison.app A) ≫ 𝟙 _ ≫
        M.comparison.app (T.obj A) ≫ 𝟙 _ ≫ F.map (T.μ.app A)
    simpa only [Category.id_comp] using M.multiplication_app A

end OneCell

end Monad.EMDoctrine

end CategoryTheory
