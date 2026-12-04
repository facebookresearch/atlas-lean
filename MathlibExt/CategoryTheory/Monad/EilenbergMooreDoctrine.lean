/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/CategoryTheory/Bicategory/Monad/Basic.lean` (Mathlib):
Copyright (c) 2025 Yuma Mizuno. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Yuma Mizuno
-/
module

public import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Lax
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Monads in bicategories and Eilenberg–Moore semantics

For any bicategory `B`, `Bicategory.LaxTrans.MonadBicat B` is the bicategory of lax
functors from the trivial bicategory to `B`, with lax transformations and modifications.
For `B = Cat`, evaluation gives ordinary monads and carrier-changing comparisons.
Algebra semantics is a pseudofunctor to `Cat` whose identity and composition constraints
have identity carrier components. It carries bicategorical adjunctions to adjunctions of
algebra categories. Indexed families are pseudofunctors with invertible evaluated
comparisons. No identification with slice categories or geometric model is imposed.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Bicategory

universe w₀ v₀ u₀ v u

namespace Bicategory.LaxTrans

-- The three bicategory universes enter the size of the bundled functor together.
set_option linter.checkUnivs false in
/-- Monads in a bicategory `B`, represented by lax functors from the trivial bicategory
`LocallyDiscrete (Discrete PUnit)` to `B`. With the `MonadBicat` scope open, 1-morphisms
are lax transformations and 2-morphisms are modifications. -/
@[implicit_reducible]
def MonadBicat (B : Type u₀) [Bicategory.{w₀, v₀} B] :=
  LaxFunctor (LocallyDiscrete (Discrete PUnit.{1})) B

namespace MonadBicat

open scoped Lax.LaxTrans Lax.LaxTrans.LaxFunctor

/-- The bicategory of monads in `B`: identities and composites are those of lax
transformations, and whiskering, associators and unitors are those of modifications.
It satisfies the exchange, pentagon and triangle equations of Mathlib's functor bicategory. -/
scoped instance (B : Type u₀) [Bicategory.{w₀, v₀} B] : Bicategory (MonadBicat B) :=
  inferInstanceAs (Bicategory (LaxFunctor (LocallyDiscrete (Discrete PUnit.{1})) B))

end MonadBicat

end Bicategory.LaxTrans

namespace Monad.EMDoctrine

open scoped Bicategory.LaxTrans.MonadBicat Lax.LaxTrans Lax.LaxTrans.LaxFunctor

namespace Object

/-- The category underlying a monad in `Cat` is its value at the unique context. -/
abbrev carrier (X : Bicategory.LaxTrans.MonadBicat Cat.{v, u}) : Cat.{v, u} :=
  X.obj ⟨⟨PUnit.unit⟩⟩

private theorem context_hom_eq
    (f g : (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})) ⟶ ⟨⟨PUnit.unit⟩⟩) :
    f = g := Discrete.ext (Subsingleton.elim _ _)

private theorem map₂_app (X : (Bicategory.LaxTrans.MonadBicat Cat.{v, u}))
    {f g : (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})) ⟶ ⟨⟨PUnit.unit⟩⟩}
    (η : f ⟶ g) (A : carrier X) :
    (X.map₂ η).toNatTrans.app A = eqToHom (by rw [context_hom_eq f g]) := by
  obtain rfl : f = g := context_hom_eq _ _
  rw [Subsingleton.elim η (𝟙 f), X.map₂_id]
  simp

/-- The ordinary monad of a monad in `Cat` has endofunctor `X.map id`, unit `X.mapId`,
and multiplication `X.mapComp id id`. -/
def monad (X : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})) : Monad (carrier X) where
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

/-- An ordinary monad `T` defines a lax functor from the trivial bicategory to `Cat`,
with value `C`, arrow map `T`, unity map `η`, composition map `μ` and identity 2-cell maps. -/
def ofMonad (C : Type u) [Category.{v} C] (T : Monad C) :
    Bicategory.LaxTrans.MonadBicat Cat.{v, u} where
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

/-- Evaluation of the lax functor constructed from `T` recovers `T`. -/
@[simp]
theorem ofMonad_monad (C : Type u) [Category.{v} C] (T : Monad C) :
    monad (ofMonad C T) = T := rfl

end Object

namespace OneCell

/-- The carrier functor of a lax transformation between monads in `Cat` is its component
at the unique context. -/
abbrev carrier {X Y : Bicategory.LaxTrans.MonadBicat Cat.{v, u}} (M : X ⟶ Y) :
    Object.carrier X ⥤ Object.carrier Y :=
  (M.app ⟨⟨PUnit.unit⟩⟩).toFunctor

/-- Evaluation of a lax transformation gives `λ : F ⋙ S ⟶ T ⋙ F`, satisfying
`η^S_(F A) ≫ λ_A = F(η^T_A)` and
`μ^S_(F A) ≫ λ_A = S(λ_A) ≫ λ_(T A) ≫ F(μ^T_A)`. -/
def baseChange {X Y : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})} (M : X ⟶ Y) :
    EMBaseChange (Object.monad X) (Object.monad Y) (carrier M) where
  comparison :=
    (M.naturality (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))).toNatTrans
  unit_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans (M.naturality_id ⟨⟨PUnit.unit⟩⟩))
    exact h A
  multiplication_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans
      (M.naturality_comp (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) (𝟙 _)))
    exact h A

/-- A lax transformation acts on algebras by `(A,a) ↦ (F A,λ_A ≫ F(a))`, and on
morphisms by the image of their carrier morphisms under `F`. -/
def lift {X Y : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})} (M : X ⟶ Y) :
    (Object.monad X).Algebra ⥤ (Object.monad Y).Algebra :=
  (baseChange M).lift

/-- An ordinary monad comparison gives a lax transformation between the corresponding
monads in `Cat`, with component `F` and naturality component `λ`. -/
def ofBaseChange {C D : Type u} [Category.{v} C] [Category.{v} D]
    {T : Monad C} {S : Monad D} {F : C ⥤ D} (M : EMBaseChange T S F) :
    Object.ofMonad C T ⟶ Object.ofMonad D S where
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

namespace TwoCell

/-- The carrier transformation of a modification is its component at the unique context. -/
abbrev carrier {X Y : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})} {M N : X ⟶ Y} (α : M ⟶ N) :
    OneCell.carrier M ⟶ OneCell.carrier N := (α.as.app ⟨⟨PUnit.unit⟩⟩).toNatTrans

/-- Evaluation of a modification gives the square
`S(α_A) ≫ N.λ_A = M.λ_A ≫ α_(T A)` for the evaluated monad comparisons. -/
def baseChange {X Y : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})} {M N : X ⟶ Y} (α : M ⟶ N) :
    EMBaseChange.TwoCell (OneCell.baseChange M) (OneCell.baseChange N) where
  carrier := carrier α
  compatibility_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans
      (α.as.naturality (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))))
    exact h A

/-- A modification acts on algebras with carrier component `α.carrier.app A.A`. -/
def lift {X Y : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})} {M N : X ⟶ Y} (α : M ⟶ N) :
    OneCell.lift M ⟶ OneCell.lift N :=
  (baseChange α).lift

/-- Algebra semantics sends the identity modification to the identity transformation. -/
@[simp]
theorem lift_id {X Y : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})} (M : X ⟶ Y) :
    lift (𝟙 M) = 𝟙 (OneCell.lift M) := by
  ext A
  rfl

/-- Algebra semantics preserves composition of modifications in its given order. -/
@[simp]
theorem lift_comp {X Y : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})} {M N P : X ⟶ Y}
    (α : M ⟶ N) (β : N ⟶ P) : lift (α ≫ β) = lift α ≫ lift β := by
  ext A
  rfl

/-- An ordinary compatible transformation gives a modification between the corresponding
lax transformations, with that carrier transformation as its component. -/
def ofBaseChange {C D : Type u} [Category.{v} C] [Category.{v} D]
    {T : Monad C} {S : Monad D} {F Q : C ⥤ D}
    {M : EMBaseChange T S F} {N : EMBaseChange T S Q} (α : EMBaseChange.TwoCell M N) :
    OneCell.ofBaseChange M ⟶ OneCell.ofBaseChange N where
  as :=
    { app _ := α.carrier.toCatHom₂
      naturality _ := by
        apply Cat.Hom₂.ext
        ext A
        exact α.compatibility_app A }

end TwoCell

namespace OneCell

private theorem identity_comparison (X : Bicategory.LaxTrans.MonadBicat Cat.{v, u})
    (A : Object.carrier X) :
    (baseChange (𝟙 X)).comparison.app A = 𝟙 ((Object.monad X).obj A) := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

private theorem composite_comparison {X Y Z : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})}
    (M : X ⟶ Y) (N : Y ⟶ Z) (A : Object.carrier X) :
    (baseChange (M ≫ N)).comparison.app A =
      (baseChange N).comparison.app ((carrier M).obj A) ≫
        (carrier N).map ((baseChange M).comparison.app A) := by
  change 𝟙 _ ≫ (baseChange N).comparison.app ((carrier M).obj A) ≫ 𝟙 _ ≫
      (carrier N).map ((baseChange M).comparison.app A) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The identity lax transformation acts as the identity on algebras up to a natural
isomorphism with identity forward and inverse carrier components. -/
def liftIdIso (X : Bicategory.LaxTrans.MonadBicat Cat.{v, u}) :
    lift (𝟙 X) ≅ 𝟭 (Object.monad X).Algebra :=
  NatIso.ofComponents
    (fun A => Monad.Algebra.isoMk (Iso.refl _) (by
      change (Object.monad X).map (𝟙 A.A) ≫ A.a =
        ((baseChange (𝟙 X)).comparison.app A.A ≫ A.a) ≫ 𝟙 A.A
      rw [identity_comparison, Functor.map_id, Category.comp_id]
      rfl))
    (by
      intro A B f
      apply Monad.Algebra.Hom.ext
      change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
      rw [Category.comp_id, Category.id_comp])

/-- Composition of lax transformations acts as the composite algebra transports up to
an isomorphism with identity forward and inverse carrier components. -/
def liftCompIso {X Y Z : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})} (M : X ⟶ Y) (N : Y ⟶ Z) :
    lift (M ≫ N) ≅ lift M ⋙ lift N :=
  NatIso.ofComponents
    (fun A => Monad.Algebra.isoMk (Iso.refl _) (by
      change (Object.monad Z).map (𝟙 _) ≫
          ((baseChange N).comparison.app ((carrier M).obj A.A) ≫
            (carrier N).map ((baseChange M).comparison.app A.A ≫ (carrier M).map A.a)) =
        ((𝟙 _ ≫ (baseChange N).comparison.app ((carrier M).obj A.A) ≫ 𝟙 _ ≫
            (carrier N).map ((baseChange M).comparison.app A.A) ≫ 𝟙 _) ≫
          (carrier N).map ((carrier M).map A.a)) ≫ 𝟙 _
      simp only [Functor.map_id, Functor.map_comp, Category.id_comp, Category.comp_id,
        Category.assoc]))
    (by
      intro A B f
      apply Monad.Algebra.Hom.ext
      change (carrier N).map ((carrier M).map f.f) ≫ 𝟙 _ =
        𝟙 _ ≫ (carrier N).map ((carrier M).map f.f)
      rw [Category.comp_id, Category.id_comp])

/-- A lax transformation with invertible evaluated comparison gives a strong monad
comparison with the same unit and multiplication equations. -/
def strongBaseChange {X Y : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})} (M : X ⟶ Y)
    [IsIso (baseChange M).comparison] :
    StrongEMBaseChange (Object.monad X) (Object.monad Y) (carrier M) where
  toEMBaseChange := baseChange M
  comparison_isIso := inferInstance

/-- An invertible evaluated comparison identifies free-algebra transports. The hom carrier
is the comparison component, and the inverse carrier is its categorical inverse. -/
def freeIso {X Y : Bicategory.LaxTrans.MonadBicat Cat.{v, u}} (M : X ⟶ Y)
    [IsIso (baseChange M).comparison] :
    carrier M ⋙ (Object.monad Y).free ≅ (Object.monad X).free ⋙ lift M :=
  (strongBaseChange M).freeIso

end OneCell

/-- Algebra semantics sends a monad in `Cat` to its algebra category, a lax transformation
to `(A,a) ↦ (F A,λ_A ≫ F(a))`, and a modification to its carrier components. The identity
and composition isomorphisms have identity carrier maps in both directions. The
pseudofunctor satisfies both whiskering laws and associator and unitor preservation. -/
def semantics : Pseudofunctor (Bicategory.LaxTrans.MonadBicat Cat.{v, u}) Cat.{v, max v u} where
  obj X := Cat.of (Object.monad X).Algebra
  map M := (OneCell.lift M).toCatHom
  map₂ α := (TwoCell.lift α).toCatHom₂
  map₂_id M := congrArg NatTrans.toCatHom₂ (TwoCell.lift_id M)
  map₂_comp α β := congrArg NatTrans.toCatHom₂ (TwoCell.lift_comp α β)
  mapId X := Cat.Hom.isoMk (OneCell.liftIdIso X)
  mapComp M N := Cat.Hom.isoMk (OneCell.liftCompIso M N)
  map₂_whisker_left := by
    intro X Y Z M N P α
    apply Cat.Hom₂.ext
    ext A
    apply Monad.Algebra.Hom.ext
    change (TwoCell.carrier α).app ((OneCell.carrier M).obj A.A) =
      𝟙 _ ≫ (TwoCell.carrier α).app ((OneCell.carrier M).obj A.A) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  map₂_whisker_right := by
    intro X Y Z M N α P
    apply Cat.Hom₂.ext
    ext A
    apply Monad.Algebra.Hom.ext
    change (OneCell.carrier P).map ((TwoCell.carrier α).app A.A) =
      𝟙 _ ≫ (OneCell.carrier P).map ((TwoCell.carrier α).app A.A) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  map₂_associator := by
    intro W X Y Z L M N
    apply Cat.Hom₂.ext
    ext A
    apply Monad.Algebra.Hom.ext
    change 𝟙 _ = 𝟙 _ ≫ (OneCell.carrier N).map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor := by
    intro X Y M
    apply Cat.Hom₂.ext
    ext A
    apply Monad.Algebra.Hom.ext
    change 𝟙 _ = 𝟙 _ ≫ (OneCell.carrier M).map (𝟙 _) ≫ 𝟙 _
    simp
  map₂_right_unitor := by
    intro X Y M
    apply Cat.Hom₂.ext
    ext A
    apply Monad.Algebra.Hom.ext
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp

/-- Algebra semantics sends a bicategorical adjunction between monads in `Cat` to an
adjunction of algebra transports. The unit is
`semantics.mapId.inv ≫ semantics.map₂ unit ≫ semantics.mapComp.hom`, and the counit is
`semantics.mapComp.inv ≫ semantics.map₂ counit ≫ semantics.mapId.hom`, evaluated in `Cat`. -/
def liftAdjunction {X Y : (Bicategory.LaxTrans.MonadBicat Cat.{v, u})} {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) : OneCell.lift f ⊣ OneCell.lift g :=
  CategoryTheory.Adjunction.ofCat (semantics.mapAdjunction A)

/-- An indexed family of monads in `Cat` is a pseudofunctor from a bicategory `B` such
that every evaluated comparison `F ⋙ S ⟶ T ⋙ F` is invertible. -/
structure IndexedDoctrine (B : Type u₀) [Bicategory.{w₀, v₀} B] where
  /-- The pseudofunctor of monads in `Cat`, lax transformations and modifications. -/
  toPseudofunctor : Pseudofunctor B (Bicategory.LaxTrans.MonadBicat Cat.{v, u})
  /-- Invertibility of each evaluated substitution comparison. -/
  comparison_isIso : ∀ {X Y : B} (f : X ⟶ Y),
    IsIso (OneCell.baseChange (toPseudofunctor.map f)).comparison

namespace IndexedDoctrine

variable {B : Type u₀} [Bicategory.{w₀, v₀} B]

/-- Each evaluated comparison along `f` in an indexed family is invertible. -/
instance (D : IndexedDoctrine.{w₀, v₀, u₀, v, u} B) {X Y : B} (f : X ⟶ Y) :
    IsIso (OneCell.baseChange (D.toPseudofunctor.map f)).comparison :=
  D.comparison_isIso f

/-- Substitution along `f` identifies free-algebra transports. Its hom carrier at `A` is
the evaluated comparison component, and its inverse carrier is the component's inverse. -/
def freeBaseChangeIso (D : IndexedDoctrine.{w₀, v₀, u₀, v, u} B) {X Y : B} (f : X ⟶ Y) :
    OneCell.carrier (D.toPseudofunctor.map f) ⋙ (Object.monad (D.toPseudofunctor.obj Y)).free ≅
      (Object.monad (D.toPseudofunctor.obj X)).free ⋙ OneCell.lift (D.toPseudofunctor.map f) :=
  OneCell.freeIso (D.toPseudofunctor.map f)

end IndexedDoctrine

/-- Any pseudofunctor of monads in `Cat` gives a pseudofunctor of algebra categories by
composition with `semantics`; invertibility of its evaluated monad comparisons is not required. -/
def algebraSemantics {B : Type u₀} [Bicategory.{w₀, v₀} B]
    (D : Pseudofunctor B (Bicategory.LaxTrans.MonadBicat Cat.{v, u})) :
    Pseudofunctor B Cat.{v, max v u} :=
  D.comp semantics

end Monad.EMDoctrine

end CategoryTheory
