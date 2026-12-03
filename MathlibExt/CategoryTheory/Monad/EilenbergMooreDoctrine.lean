/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Lax
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Ordinary Eilenberg–Moore semantics

The monadic doctrine uses the native bicategory of lax functors from the trivial
bicategory to `Cat`, with lax transformations and modifications. Evaluation gives
ordinary monads and carrier-changing comparisons, and their action on native
Eilenberg–Moore algebras. Algebra semantics is a pseudofunctor to `Cat` whose identity
and composition constraints have identity carrier components. An indexed doctrine is a
pseudofunctor into this bicategory whose evaluated comparisons are invertible; its slice
form specifies fiber equivalences with `Over X` and identifies conjugated substitution with
`Over.pullback`. A doctrinal adjunction is a native adjunction in this bicategory, and
algebra semantics carries it to an adjunction of algebra categories. No
infinity-categorical or geometric coherence is asserted.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Bicategory

universe w₀ v₀ u₀ v u

namespace Monad.EMDoctrine

open scoped Lax.LaxTrans Lax.LaxTrans.LaxFunctor

-- Explicit carrier universes are independent; only the bundled functor type uses their maximum.
set_option linter.checkUnivs false in
/-- Lax functors from the trivial bicategory to `Cat.{v,u}`. Under Mathlib's scoped
`Lax.LaxTrans` structures, their arrows are lax transformations and their 2-cells are
modifications. -/
abbrev Object := LaxFunctor (LocallyDiscrete (Discrete PUnit.{1})) Cat.{v, u}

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

/-- A native modification between doctrine arrows, with component natural transformations
satisfying the comparison square at the unique context. -/
abbrev TwoCell {X Y : Object.{v, u}} (M N : OneCell X Y) := M ⟶ N

namespace TwoCell

/-- The carrier natural transformation is the modification's component at the unique context. -/
abbrev carrier {X Y : Object.{v, u}} {M N : OneCell X Y} (α : TwoCell M N) :
    OneCell.carrier M ⟶ OneCell.carrier N := (α.as.app ⟨⟨PUnit.unit⟩⟩).toNatTrans

/-- Evaluating the modification square gives
`S(α_A) ≫ N.λ_A = M.λ_A ≫ α_(T A)` for the two ordinary comparisons. -/
def baseChange {X Y : Object.{v, u}} {M N : OneCell X Y} (α : TwoCell M N) :
    EMBaseChange.TwoCell (OneCell.baseChange M) (OneCell.baseChange N) where
  carrier := carrier α
  compatibility_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans
      (α.as.naturality (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))))
    exact h A

/-- A modification acts on algebras with carrier component `α.carrier.app A.A`. -/
def lift {X Y : Object.{v, u}} {M N : OneCell X Y} (α : TwoCell M N) :
    OneCell.lift M ⟶ OneCell.lift N :=
  (baseChange α).lift

/-- The algebra action of the identity modification is the identity transformation. -/
@[simp]
theorem lift_id {X Y : Object.{v, u}} (M : OneCell X Y) :
    lift (𝟙 M) = 𝟙 (OneCell.lift M) := by
  ext A
  rfl

/-- The algebra action preserves composition of modifications in its given order. -/
@[simp]
theorem lift_comp {X Y : Object.{v, u}} {M N P : OneCell X Y}
    (α : TwoCell M N) (β : TwoCell N P) : lift (α ≫ β) = lift α ≫ lift β := by
  ext A
  rfl

/-- An ordinary compatible transformation defines a modification between the corresponding
unit-indexed doctrine arrows, with that transformation as its component. -/
def ofBaseChange {C D : Type u} [Category.{v} C] [Category.{v} D]
    {T : Monad C} {S : Monad D} {F Q : C ⥤ D}
    {M : EMBaseChange T S F} {N : EMBaseChange T S Q} (α : EMBaseChange.TwoCell M N) :
    TwoCell (OneCell.ofBaseChange M) (OneCell.ofBaseChange N) where
  as :=
    { app _ := α.carrier.toCatHom₂
      naturality _ := by
        apply Cat.Hom₂.ext
        ext A
        exact α.compatibility_app A }

end TwoCell

namespace OneCell

private theorem identity_comparison (X : Object.{v, u}) (A : X.carrier) :
    (baseChange (𝟙 X)).comparison.app A = 𝟙 (X.monad.obj A) := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

private theorem composite_comparison {X Y Z : Object.{v, u}}
    (M : OneCell X Y) (N : OneCell Y Z) (A : X.carrier) :
    (baseChange (M ≫ N)).comparison.app A =
      (baseChange N).comparison.app ((carrier M).obj A) ≫
        (carrier N).map ((baseChange M).comparison.app A) := by
  change 𝟙 _ ≫ (baseChange N).comparison.app ((carrier M).obj A) ≫ 𝟙 _ ≫
      (carrier N).map ((baseChange M).comparison.app A) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The identity doctrine arrow acts as the identity on algebras up to a natural isomorphism;
both its forward and inverse carrier components are identities. -/
def liftIdIso (X : Object.{v, u}) : lift (𝟙 X : OneCell X X) ≅ 𝟭 X.monad.Algebra :=
  NatIso.ofComponents
    (fun A => Monad.Algebra.isoMk (Iso.refl _) (by
      change X.monad.map (𝟙 A.A) ≫ A.a =
        ((baseChange (𝟙 X)).comparison.app A.A ≫ A.a) ≫ 𝟙 A.A
      rw [identity_comparison, Functor.map_id, Category.comp_id]
      rfl))
    (by
      intro A B f
      apply Monad.Algebra.Hom.ext
      change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
      rw [Category.comp_id, Category.id_comp])

/-- The composite doctrine arrow acts as the composite algebra transports up to a natural
isomorphism with identity forward and inverse carrier components. -/
def liftCompIso {X Y Z : Object.{v, u}} (M : OneCell X Y) (N : OneCell Y Z) :
    lift (M ≫ N) ≅ lift M ⋙ lift N :=
  NatIso.ofComponents
    (fun A => Monad.Algebra.isoMk (Iso.refl _) (by
      change Z.monad.map (𝟙 _) ≫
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

/-- When the comparison of a doctrine arrow is invertible, it defines a strong ordinary
monad comparison with the same unit and multiplication equations. -/
def strongBaseChange {X Y : Object.{v, u}} (M : OneCell X Y)
    [IsIso (baseChange M).comparison] : StrongEMBaseChange X.monad Y.monad (carrier M) where
  toEMBaseChange := baseChange M
  comparison_isIso := inferInstance

/-- An invertible doctrine comparison identifies free-algebra transports. The hom carrier
is the comparison component and the inverse carrier is its categorical inverse. -/
def freeIso {X Y : Object.{v, u}} (M : OneCell X Y) [IsIso (baseChange M).comparison] :
    carrier M ⋙ Y.monad.free ≅ X.monad.free ⋙ lift M := (strongBaseChange M).freeIso

end OneCell

/-- The algebra semantic pseudofunctor sends a unit-indexed monad to its algebra category,
an arrow to `(A,a) ↦ (F A,λ_A ≫ F(a))`, and a modification to its carrier components.
Its identity and composition isomorphisms have identity carrier maps in both directions;
it satisfies both whiskering laws and the associator and unitor preservation laws. -/
def semantics : Pseudofunctor Object.{v, u} Cat.{v, max v u} where
  obj X := Cat.of X.monad.Algebra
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


/-- A doctrinal adjunction is a native adjunction between monadic doctrine arrows.
Its algebra semantics is the adjunction `lift f ⊣ lift g` obtained by applying the semantic
pseudofunctor to the native unit, counit, and triangle identities. -/
abbrev DoctrinalAdjunction {X Y : Object.{v, u}} (f : OneCell X Y) (g : OneCell Y X) :=
  Bicategory.Adjunction f g

/-- Algebra semantics carries a native doctrinal adjunction to an adjunction of algebra
transport functors. Its unit and counit are respectively
`semantics.mapId.inv ≫ semantics.map₂ unit ≫ semantics.mapComp.hom` and
`semantics.mapComp.inv ≫ semantics.map₂ counit ≫ semantics.mapId.hom`, evaluated in `Cat`. -/
def DoctrinalAdjunction.lift {X Y : Object.{v, u}} {f : OneCell X Y} {g : OneCell Y X}
    (A : DoctrinalAdjunction f g) : OneCell.lift f ⊣ OneCell.lift g :=
  CategoryTheory.Adjunction.ofCat (semantics.mapAdjunction A)

/-- A pseudofunctor from a bicategory `B` to the monadic doctrine such that, for every
1-morphism `f`, the evaluated comparison `F ⋙ S ⟶ T ⋙ F` of `toPseudofunctor.map f`
is invertible. -/
structure IndexedDoctrine (B : Type u₀) [Bicategory.{w₀, v₀} B] where
  /-- The pseudofunctor of unit-indexed monads, lax transformations and modifications. -/
  toPseudofunctor : Pseudofunctor B Object.{v, u}
  /-- Invertibility of each evaluated substitution comparison. -/
  comparison_isIso : ∀ {X Y : B} (f : X ⟶ Y),
    IsIso (OneCell.baseChange (toPseudofunctor.map f)).comparison

namespace IndexedDoctrine

variable {B : Type u₀} [Bicategory.{w₀, v₀} B]

/-- The supplied invertibility of the evaluated comparison along `f`. -/
instance (D : IndexedDoctrine.{w₀, v₀, u₀, v, u} B) {X Y : B} (f : X ⟶ Y) :
    IsIso (OneCell.baseChange (D.toPseudofunctor.map f)).comparison :=
  D.comparison_isIso f

/-- Substitution along `f` identifies transported free algebras with free algebras: the hom
carrier at `A` is the evaluated comparison component and the inverse carrier is its inverse. -/
def freeBaseChangeIso (D : IndexedDoctrine.{w₀, v₀, u₀, v, u} B) {X Y : B} (f : X ⟶ Y) :
    OneCell.carrier (D.toPseudofunctor.map f) ⋙ (D.toPseudofunctor.obj Y).monad.free ≅
      (D.toPseudofunctor.obj X).monad.free ⋙ OneCell.lift (D.toPseudofunctor.map f) :=
  OneCell.freeIso (D.toPseudofunctor.map f)

/-- The pseudofunctor of algebra categories, the composite of the indexed doctrine with
`semantics`. -/
def algebraSemantics (D : IndexedDoctrine.{w₀, v₀, u₀, v, u} B) :
    Pseudofunctor B Cat.{v, max v u} :=
  D.toPseudofunctor.comp semantics

end IndexedDoctrine

/-- An indexed monadic doctrine on the slices of `C`. Its fiber over `X` is equivalent to
`Over X`, and the substitution carrier along `f : X ⟶ Y`, conjugated by these equivalences,
is isomorphic to `Over.pullback f`. -/
structure SliceIndexedDoctrine (C : Type u) [Category.{v} C] [Limits.HasPullbacks C] where
  /-- The indexed doctrine on the locally discrete bicategory of `Cᵒᵖ`. -/
  indexed : IndexedDoctrine.{v, v, u, v, u} (LocallyDiscrete Cᵒᵖ)
  /-- The equivalence between the fiber over `X` and the slice `Over X`. -/
  fiberEquivalence (X : C) :
    (indexed.toPseudofunctor.obj (.mk (.op X))).carrier ≌ Over X
  /-- The conjugated substitution carrier along `f` is pullback along `f`. -/
  reindexIso {X Y : C} (f : X ⟶ Y) :
    (fiberEquivalence Y).inverse ⋙ OneCell.carrier (indexed.toPseudofunctor.map (.mk f.op)) ⋙
      (fiberEquivalence X).functor ≅ Over.pullback f

namespace SliceIndexedDoctrine

variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]

/-- Cancelling the source fiber equivalence by its unit gives
`carrier_f ⋙ e_X ≅ e_Y ⋙ Over.pullback f`; at `A` its forward component is
`e_X(carrier_f(unit_A)) ≫ reindexIso_(e_Y A)`. -/
def reindexCarrierIso (D : SliceIndexedDoctrine C) {X Y : C} (f : X ⟶ Y) :
    OneCell.carrier (D.indexed.toPseudofunctor.map (.mk f.op)) ⋙
        (D.fiberEquivalence X).functor ≅
      (D.fiberEquivalence Y).functor ⋙ Over.pullback f :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (D.fiberEquivalence Y).unitIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (D.fiberEquivalence Y).functor (D.reindexIso f)

end SliceIndexedDoctrine

end Monad.EMDoctrine

end CategoryTheory
