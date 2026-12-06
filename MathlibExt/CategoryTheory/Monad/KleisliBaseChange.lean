/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
public import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# Strong base change on Kleisli categories

An invertible monad comparison `S F ≅ F T` transports a Kleisli arrow by applying
`F` and then the inverse comparison. Compatible carrier transformations act on these
transport functors. The constructions preserve identity, vertical composition and
horizontal composition through their canonical comparison isomorphisms.

The left and right adjoints of the Kleisli adjunction commute with this transport.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Monad.StrongEMBaseChange

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable {T : Monad C} {S : Monad D} {U : Monad E}
variable {F : C ⥤ D} {Q : D ⥤ E}

/-- Transport a Kleisli object `X` to `F.obj X.of` and an arrow `f` to
`F.map f.of ≫ M.comparisonIso.inv.app Y.of`, where `Y` is the arrow's target. -/
def kleisliFunctor (M : StrongEMBaseChange T S F) : Kleisli T ⥤ Kleisli S where
  obj X := Kleisli.mk S (F.obj X.of)
  map {X Y} f := ⟨F.map f.of ≫ M.comparisonIso.inv.app Y.of⟩
  map_id X := by
    apply Kleisli.hom_ext
    change F.map (T.η.app X.of) ≫ M.comparisonIso.inv.app X.of =
      S.η.app (F.obj X.of)
    rw [← M.unit_app]
    calc
      (S.η.app (F.obj X.of) ≫ M.comparisonIso.hom.app X.of) ≫
            M.comparisonIso.inv.app X.of =
          S.η.app (F.obj X.of) ≫
            (M.comparisonIso.hom.app X.of ≫ M.comparisonIso.inv.app X.of) :=
        Category.assoc _ _ _
      _ = S.η.app (F.obj X.of) ≫ 𝟙 _ := congrArg
        (fun k => S.η.app (F.obj X.of) ≫ k)
        (M.comparisonIso.hom_inv_id_app X.of)
      _ = _ := Category.comp_id _
  map_comp {X Y Z} f g := by
    apply Kleisli.hom_ext
    change F.map (f.of ≫ T.map g.of ≫ T.μ.app Z.of) ≫
        M.comparisonIso.inv.app Z.of =
      (F.map f.of ≫ M.comparisonIso.inv.app Y.of) ≫
        S.map (F.map g.of ≫ M.comparisonIso.inv.app Z.of) ≫
          S.μ.app (F.obj Z.of)
    have hmu :
        F.map (T.μ.app Z.of) ≫ M.comparisonIso.inv.app Z.of =
          M.comparisonIso.inv.app (T.obj Z.of) ≫
            S.map (M.comparisonIso.inv.app Z.of) ≫
              S.μ.app (F.obj Z.of) := by
      apply (cancel_mono (M.comparisonIso.hom.app Z.of)).1
      have hleft :
          (F.map (T.μ.app Z.of) ≫ M.comparisonIso.inv.app Z.of) ≫
              M.comparisonIso.hom.app Z.of = F.map (T.μ.app Z.of) := by
        calc
          _ = F.map (T.μ.app Z.of) ≫
                (M.comparisonIso.inv.app Z.of ≫
                  M.comparisonIso.hom.app Z.of) := Category.assoc _ _ _
          _ = F.map (T.μ.app Z.of) ≫ 𝟙 _ := congrArg
            (fun k => F.map (T.μ.app Z.of) ≫ k)
            (M.comparisonIso.inv_hom_id_app Z.of)
          _ = _ := Category.comp_id _
      have hright :
          (M.comparisonIso.inv.app (T.obj Z.of) ≫
                S.map (M.comparisonIso.inv.app Z.of) ≫
                  S.μ.app (F.obj Z.of)) ≫
              M.comparisonIso.hom.app Z.of = F.map (T.μ.app Z.of) := by
        calc
          _ = M.comparisonIso.inv.app (T.obj Z.of) ≫
                ((S.map (M.comparisonIso.inv.app Z.of) ≫
                    S.μ.app (F.obj Z.of)) ≫
                  M.comparisonIso.hom.app Z.of) := Category.assoc _ _ _
          _ = M.comparisonIso.inv.app (T.obj Z.of) ≫
                (S.map (M.comparisonIso.inv.app Z.of) ≫
                  (S.μ.app (F.obj Z.of) ≫
                    M.comparisonIso.hom.app Z.of)) := congrArg
              (fun k => M.comparisonIso.inv.app (T.obj Z.of) ≫ k)
              (Category.assoc _ _ _)
          _ = M.comparisonIso.inv.app (T.obj Z.of) ≫
                (S.map (M.comparisonIso.inv.app Z.of) ≫
                  (S.map (M.comparisonIso.hom.app Z.of) ≫
                    M.comparisonIso.hom.app (T.obj Z.of) ≫
                      F.map (T.μ.app Z.of))) := congrArg
              (fun k => M.comparisonIso.inv.app (T.obj Z.of) ≫
                (S.map (M.comparisonIso.inv.app Z.of) ≫ k))
              (M.multiplication_app Z.of)
          _ = M.comparisonIso.inv.app (T.obj Z.of) ≫
                ((S.map (M.comparisonIso.inv.app Z.of) ≫
                    S.map (M.comparisonIso.hom.app Z.of)) ≫
                  (M.comparisonIso.hom.app (T.obj Z.of) ≫
                    F.map (T.μ.app Z.of))) := congrArg
              (fun k => M.comparisonIso.inv.app (T.obj Z.of) ≫ k)
              (Category.assoc _ _ _).symm
          _ = M.comparisonIso.inv.app (T.obj Z.of) ≫
                (M.comparisonIso.hom.app (T.obj Z.of) ≫
                  F.map (T.μ.app Z.of)) := congrArg
              (fun k => M.comparisonIso.inv.app (T.obj Z.of) ≫ k)
              ((Category.assoc _ _ _).trans
                ((S.mapIso (M.comparisonIso.app Z.of)).inv_hom_id_assoc
                  (M.comparisonIso.hom.app (T.obj Z.of) ≫
                    F.map (T.μ.app Z.of))))
          _ = (M.comparisonIso.inv.app (T.obj Z.of) ≫
                M.comparisonIso.hom.app (T.obj Z.of)) ≫
                  F.map (T.μ.app Z.of) := (Category.assoc _ _ _).symm
          _ = _ := by
            rw [M.comparisonIso.inv_hom_id_app, Category.id_comp]
      exact hleft.trans hright.symm
    have hnatural :
        F.map (T.map g.of) ≫ M.comparisonIso.inv.app (T.obj Z.of) =
          M.comparisonIso.inv.app Y.of ≫ S.map (F.map g.of) := by
      simpa only [Functor.comp_map] using M.comparisonIso.inv.naturality g.of
    rw [F.map_comp, F.map_comp, S.map_comp]
    simp only [Category.assoc]
    slice_lhs 3 5 => exact hmu
    slice_lhs 2 4 =>
      exact (reassoc_of% hnatural)
        (S.map (M.comparisonIso.inv.app Z.of))
    simp only [Category.assoc]

/-- The carrier of a transported Kleisli object is `F.obj X.of`. -/
@[simp]
theorem kleisliFunctor_obj_of (M : StrongEMBaseChange T S F) (X : Kleisli T) :
    (M.kleisliFunctor.obj X).of = F.obj X.of :=
  rfl

/-- A transported Kleisli arrow is represented by `F.map f.of` followed by the inverse
comparison at its target. -/
@[simp]
theorem kleisliFunctor_map_of (M : StrongEMBaseChange T S F)
    {X Y : Kleisli T} (f : X ⟶ Y) :
    (M.kleisliFunctor.map f).of =
      F.map f.of ≫ M.comparisonIso.inv.app Y.of :=
  rfl

variable {F₁ F₂ F₃ : C ⥤ D}

/-- Compatibility of a carrier 2-cell with the inverse strong monad comparison. -/
theorem inverse_compatibility (M : StrongEMBaseChange T S F₁)
    (N : StrongEMBaseChange T S F₂)
    (α : EMBaseChange.TwoCell M.toEMBaseChange N.toEMBaseChange) (X : C) :
    M.comparisonIso.inv.app X ≫ S.map (α.carrier.app X) =
      α.carrier.app (T.obj X) ≫ N.comparisonIso.inv.app X := by
  have hcompat :
      S.map (α.carrier.app X) ≫ N.comparisonIso.hom.app X =
        M.comparisonIso.hom.app X ≫ α.carrier.app (T.obj X) :=
    α.compatibility_app X
  apply (cancel_mono (N.comparisonIso.hom.app X)).1
  have h₁ :
      (M.comparisonIso.inv.app X ≫ S.map (α.carrier.app X)) ≫
          N.comparisonIso.hom.app X =
        M.comparisonIso.inv.app X ≫
          (S.map (α.carrier.app X) ≫ N.comparisonIso.hom.app X) :=
    Category.assoc _ _ _
  have h₂ :
      M.comparisonIso.inv.app X ≫
          (S.map (α.carrier.app X) ≫ N.comparisonIso.hom.app X) =
        M.comparisonIso.inv.app X ≫
          (M.comparisonIso.hom.app X ≫ α.carrier.app (T.obj X)) :=
    congrArg (fun k => M.comparisonIso.inv.app X ≫ k) hcompat
  have h₃ :
      M.comparisonIso.inv.app X ≫
          (M.comparisonIso.hom.app X ≫ α.carrier.app (T.obj X)) =
        α.carrier.app (T.obj X) :=
    M.comparisonIso.inv_hom_id_app_assoc X _
  have h₄ :
      (α.carrier.app (T.obj X) ≫ N.comparisonIso.inv.app X) ≫
          N.comparisonIso.hom.app X = α.carrier.app (T.obj X) := by
    calc
      _ = α.carrier.app (T.obj X) ≫
            (N.comparisonIso.inv.app X ≫ N.comparisonIso.hom.app X) :=
        Category.assoc _ _ _
      _ = α.carrier.app (T.obj X) ≫ 𝟙 _ := congrArg
        (fun k => α.carrier.app (T.obj X) ≫ k)
        (N.comparisonIso.inv_hom_id_app X)
      _ = _ := Category.comp_id _
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

/-- A compatible carrier 2-cell acts naturally on the induced Kleisli transports. -/
def kleisliNatTrans (M : StrongEMBaseChange T S F₁)
    (N : StrongEMBaseChange T S F₂)
    (α : EMBaseChange.TwoCell M.toEMBaseChange N.toEMBaseChange) :
    M.kleisliFunctor ⟶ N.kleisliFunctor where
  app X := (Kleisli.Adjunction.toKleisli S).map (α.carrier.app X.of)
  naturality := by
    intro X Y f
    apply Kleisli.hom_ext
    dsimp only [Kleisli.category, Kleisli.Adjunction.toKleisli, kleisliFunctor]
    rw [Kleisli.category_comp_of S, Kleisli.category_comp_of S]
    simp only [S.map_comp, Category.assoc]
    slice_lhs 4 5 => exact S.right_unit (F₂.obj Y.of)
    simp only [Category.comp_id]
    let h := F₂.map f.of ≫ N.comparisonIso.inv.app Y.of
    have hunit :
        S.η.app (F₂.obj X.of) ≫ S.map h ≫
            S.μ.app (F₂.obj Y.of) = h := by
      rw [← S.η.naturality_assoc h, Functor.id_map]
      dsimp only [Functor.comp_obj]
      calc
        _ = h ≫ 𝟙 _ := congrArg (fun k => h ≫ k)
          (S.left_unit (F₂.obj Y.of))
        _ = h := Category.comp_id _
    calc
      F₁.map f.of ≫ M.comparisonIso.inv.app Y.of ≫
          S.map (α.carrier.app Y.of) =
        F₁.map f.of ≫
          (α.carrier.app (T.obj Y.of) ≫ N.comparisonIso.inv.app Y.of) :=
            congrArg (fun k => F₁.map f.of ≫ k)
              (inverse_compatibility M N α Y.of)
      _ = (F₁.map f.of ≫ α.carrier.app (T.obj Y.of)) ≫
          N.comparisonIso.inv.app Y.of := (Category.assoc _ _ _).symm
      _ = (α.carrier.app X.of ≫ F₂.map f.of) ≫
          N.comparisonIso.inv.app Y.of :=
            congrArg (fun k => k ≫ N.comparisonIso.inv.app Y.of)
              (α.carrier.naturality f.of)
      _ = α.carrier.app X.of ≫ h := Category.assoc _ _ _
      _ = α.carrier.app X.of ≫
          (S.η.app (F₂.obj X.of) ≫ S.map h ≫ S.μ.app (F₂.obj Y.of)) :=
            congrArg (fun k => α.carrier.app X.of ≫ k) hunit.symm
      _ = α.carrier.app X.of ≫ S.η.app (F₂.obj X.of) ≫
          S.map (F₂.map f.of) ≫ S.map (N.comparisonIso.inv.app Y.of) ≫
            S.μ.app (F₂.obj Y.of) := by
              simp only [h, S.map_comp, Category.assoc]

/-- The component induced by a compatible carrier transformation is represented by
`α.carrier.app X.of ≫ S.η.app (F₂.obj X.of)`. -/
@[simp]
theorem kleisliNatTrans_app_of (M : StrongEMBaseChange T S F₁)
    (N : StrongEMBaseChange T S F₂)
    (α : EMBaseChange.TwoCell M.toEMBaseChange N.toEMBaseChange)
    (X : Kleisli T) :
    ((kleisliNatTrans M N α).app X).of =
      α.carrier.app X.of ≫ S.η.app (F₂.obj X.of) :=
  rfl

/-- The identity compatible carrier transformation induces the identity Kleisli
transformation. -/
@[simp]
theorem kleisliNatTrans_id (M : StrongEMBaseChange T S F₁) :
    kleisliNatTrans M M (EMBaseChange.TwoCell.id M.toEMBaseChange) =
      𝟙 M.kleisliFunctor := by
  ext X
  simp [kleisliNatTrans, EMBaseChange.TwoCell.id]

/-- Kleisli transformations induced by compatible carrier transformations preserve
vertical composition. -/
@[simp]
theorem kleisliNatTrans_comp
    (M : StrongEMBaseChange T S F₁)
    (N : StrongEMBaseChange T S F₂)
    (P : StrongEMBaseChange T S F₃)
    (α : EMBaseChange.TwoCell M.toEMBaseChange N.toEMBaseChange)
    (β : EMBaseChange.TwoCell N.toEMBaseChange P.toEMBaseChange) :
    kleisliNatTrans M P (α.comp β) =
      kleisliNatTrans M N α ≫ kleisliNatTrans N P β := by
  apply NatTrans.ext
  apply funext
  intro X
  exact (Kleisli.Adjunction.toKleisli S).map_comp (α.carrier.app X.of) (β.carrier.app X.of)

/-- An invertible carrier comparison `e : F₁ ≅ F₂` whose forward map satisfies
`S.map (e.hom.app X) ≫ N.comparison.app X =
  M.comparison.app X ≫ e.hom.app (T.obj X)` for every `X : C` induces an isomorphism of
Kleisli transports. At `X`, its forward and inverse components are the pure Kleisli images
of `e.hom.app X.of` and `e.inv.app X.of`, respectively. -/
def kleisliNatIso (M : StrongEMBaseChange T S F₁)
    (N : StrongEMBaseChange T S F₂) (e : F₁ ≅ F₂)
    (compatibility_app : ∀ X,
      S.map (e.hom.app X) ≫ N.comparisonIso.hom.app X =
        M.comparisonIso.hom.app X ≫ e.hom.app (T.obj X)) :
    M.kleisliFunctor ≅ N.kleisliFunctor :=
  NatIso.ofComponents
    (fun X => (Kleisli.Adjunction.toKleisli S).mapIso (e.app X.of))
    (by
      let α : EMBaseChange.TwoCell M.toEMBaseChange N.toEMBaseChange :=
        { carrier := e.hom
          compatibility_app := compatibility_app }
      intro X Y f
      exact (kleisliNatTrans M N α).naturality f)

/-- Kleisli transport along identity base change is canonically the identity functor. -/
def kleisliFunctorIdIso (T : Monad C) :
    (StrongEMBaseChange.id T).kleisliFunctor ≅ Functor.id (Kleisli T) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    apply Kleisli.hom_ext
    simp [kleisliFunctor, StrongEMBaseChange.id, EMBaseChange.id])

/-- Kleisli transport along composite strong base change is canonically composite transport. -/
def kleisliFunctorCompIso (M : StrongEMBaseChange T S F)
    (N : StrongEMBaseChange S U Q) :
    (M.comp N).kleisliFunctor ≅ M.kleisliFunctor ⋙ N.kleisliFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    apply Kleisli.hom_ext
    simp [kleisliFunctor, StrongEMBaseChange.comp, EMBaseChange.comp, Functor.map_comp,
      Category.assoc])

/-- Strong base change commutes with the left adjoints of the Kleisli adjunctions.
Both functors send `X` to the Kleisli object on `F.obj X`; the forward and inverse comparison
components are the identity Kleisli arrow, represented by `S.η.app (F.obj X)`. -/
def toKleisliIso (M : StrongEMBaseChange T S F) :
    F ⋙ Kleisli.Adjunction.toKleisli S ≅
      Kleisli.Adjunction.toKleisli T ⋙ M.kleisliFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    have hmap :
        (F ⋙ Kleisli.Adjunction.toKleisli S).map f =
          (Kleisli.Adjunction.toKleisli T ⋙ M.kleisliFunctor).map f := by
      apply Kleisli.hom_ext
      change F.map f ≫ S.η.app (F.obj Y) =
        F.map (f ≫ T.η.app Y) ≫ M.comparisonIso.inv.app Y
      have hunit : F.map (T.η.app Y) ≫ M.comparisonIso.inv.app Y =
          S.η.app (F.obj Y) := by
        rw [← M.unit_app]
        calc
          (S.η.app (F.obj Y) ≫ M.comparisonIso.hom.app Y) ≫
                M.comparisonIso.inv.app Y =
              S.η.app (F.obj Y) ≫
                (M.comparisonIso.hom.app Y ≫ M.comparisonIso.inv.app Y) :=
            Category.assoc _ _ _
          _ = S.η.app (F.obj Y) ≫ 𝟙 _ := congrArg
            (fun k => S.η.app (F.obj Y) ≫ k)
            (M.comparisonIso.hom_inv_id_app Y)
          _ = _ := Category.comp_id _
      rw [F.map_comp, Category.assoc]
      exact (congrArg (fun k => F.map f ≫ k) hunit).symm
    change (F ⋙ Kleisli.Adjunction.toKleisli S).map f ≫ 𝟙 _ =
      𝟙 _ ≫ (Kleisli.Adjunction.toKleisli T ⋙ M.kleisliFunctor).map f
    exact (Category.comp_id _).trans
      (hmap.trans (Category.id_comp _).symm))

/-- Strong base change sends a pure Kleisli arrow to the pure image of its carrier arrow. -/
theorem kleisliFunctor_map_toKleisli (M : StrongEMBaseChange T S F)
    {X Y : C} (f : X ⟶ Y) :
    M.kleisliFunctor.map ((Kleisli.Adjunction.toKleisli T).map f) =
      (Kleisli.Adjunction.toKleisli S).map (F.map f) := by
  apply Kleisli.hom_ext
  change F.map (f ≫ T.η.app Y) ≫ M.comparisonIso.inv.app Y =
    F.map f ≫ S.η.app (F.obj Y)
  have hunit : F.map (T.η.app Y) ≫ M.comparisonIso.inv.app Y =
      S.η.app (F.obj Y) := by
    rw [← M.unit_app]
    calc
      (S.η.app (F.obj Y) ≫ M.comparisonIso.hom.app Y) ≫
            M.comparisonIso.inv.app Y =
          S.η.app (F.obj Y) ≫
            (M.comparisonIso.hom.app Y ≫ M.comparisonIso.inv.app Y) :=
        Category.assoc _ _ _
      _ = S.η.app (F.obj Y) ≫ 𝟙 _ := congrArg
        (fun k => S.η.app (F.obj Y) ≫ k)
        (M.comparisonIso.hom_inv_id_app Y)
      _ = _ := Category.comp_id _
  rw [F.map_comp, Category.assoc]
  exact congrArg (fun k => F.map f ≫ k) hunit

/-- Compare the right adjoints of the Kleisli adjunctions. Its component at `X` is the
derived monad comparison `S.obj (F.obj X.of) ≅ F.obj (T.obj X.of)`. -/
def fromKleisliIso (M : StrongEMBaseChange T S F) :
    M.kleisliFunctor ⋙ Kleisli.Adjunction.fromKleisli S ≅
      Kleisli.Adjunction.fromKleisli T ⋙ F :=
  NatIso.ofComponents (fun X ↦ M.comparisonIso.app X.of) (by
    intro X Y f
    change (S.map (F.map f.of ≫ M.comparisonIso.inv.app Y.of) ≫
          S.μ.app (F.obj Y.of)) ≫ M.comparisonIso.hom.app Y.of =
      M.comparisonIso.hom.app X.of ≫
        F.map (T.map f.of ≫ T.μ.app Y.of)
    rw [S.map_comp, F.map_comp]
    simp only [Category.assoc]
    slice_lhs 3 4 => exact M.multiplication_app Y.of
    slice_lhs 2 4 =>
      exact (S.mapIso (M.comparisonIso.app Y.of)).inv_hom_id_assoc
        (M.comparisonIso.hom.app (T.obj Y.of))
    slice_lhs 1 3 =>
      exact (reassoc_of% M.comparisonIso.hom.naturality f.of)
        (F.map (T.μ.app Y.of))
    )

variable {Q₁ Q₂ : D ⥤ E}
variable {M₁ : StrongEMBaseChange T S F₁}
  {M₂ : StrongEMBaseChange T S F₂}
variable {N₁ : StrongEMBaseChange S U Q₁}
  {N₂ : StrongEMBaseChange S U Q₂}

/-- Kleisli semantics carries horizontal composition of compatible 2-cells to horizontal
composition of natural transformations, conjugated by its canonical compositors. -/
theorem kleisliNatTrans_hcomp
    (α : EMBaseChange.TwoCell M₁.toEMBaseChange M₂.toEMBaseChange)
    (β : EMBaseChange.TwoCell N₁.toEMBaseChange N₂.toEMBaseChange) :
    kleisliNatTrans (M₁.comp N₁) (M₂.comp N₂) (α.hcomp β) =
      (kleisliFunctorCompIso M₁ N₁).hom ≫
        (kleisliNatTrans M₁ M₂ α ◫ kleisliNatTrans N₁ N₂ β) ≫
          (kleisliFunctorCompIso M₂ N₂).inv := by
  ext X
  have hcentral :
      (kleisliNatTrans (M₁.comp N₁) (M₂.comp N₂) (α.hcomp β)).app X =
        (kleisliNatTrans M₁ M₂ α ◫
          kleisliNatTrans N₁ N₂ β).app X := by
    simp only [kleisliNatTrans, EMBaseChange.TwoCell.hcomp, NatTrans.hcomp_app]
    change
      (Kleisli.Adjunction.toKleisli U).map
          (β.carrier.app (F₁.obj X.of) ≫ Q₂.map (α.carrier.app X.of)) =
        (Kleisli.Adjunction.toKleisli U).map
            (β.carrier.app (F₁.obj X.of)) ≫
          N₂.kleisliFunctor.map
            ((Kleisli.Adjunction.toKleisli S).map (α.carrier.app X.of))
    calc
      _ = (Kleisli.Adjunction.toKleisli U).map
              (β.carrier.app (F₁.obj X.of)) ≫
            (Kleisli.Adjunction.toKleisli U).map
              (Q₂.map (α.carrier.app X.of)) :=
          (Kleisli.Adjunction.toKleisli U).map_comp _ _
      _ = _ := congrArg
        (fun k => (Kleisli.Adjunction.toKleisli U).map
          (β.carrier.app (F₁.obj X.of)) ≫ k)
        (N₂.kleisliFunctor_map_toKleisli (α.carrier.app X.of)).symm
  have hright :
      ((kleisliFunctorCompIso M₁ N₁).hom ≫
          ((kleisliNatTrans M₁ M₂ α ◫ kleisliNatTrans N₁ N₂ β) ≫
            (kleisliFunctorCompIso M₂ N₂).inv)).app X =
        (kleisliNatTrans M₁ M₂ α ◫
          kleisliNatTrans N₁ N₂ β).app X := by
    dsimp [kleisliFunctorCompIso, NatIso.ofComponents]
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact congrArg Kleisli.Hom.of (hcentral.trans hright.symm)

end CategoryTheory.Monad.StrongEMBaseChange
