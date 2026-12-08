/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.TwoSquare
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# Comonad comparisons across a functor

A comonad square over `F : C ⥤ D` is a native functor square `G ⋙ F ⟶ F ⋙ H` compatible
with counits and comultiplications. Its component is a map `F(G(X)) ⟶ H(F(X))`; neither
the functor nor the component is required to be invertible.

Vertical composition of the native squares composes such comparisons across different
categories. The same-category specialization retains native comonad morphisms.
-/

@[expose] public section

universe uC vC uD vD uE vE uZ vZ

namespace CategoryTheory.Comonad

open CategoryTheory

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

/-- A functor square compatible with the two comonad structures. -/
structure FunctorSquare (G : Comonad C) (H : Comonad D) (F : C ⥤ D) where
  toTwoSquare : TwoSquare G.toFunctor F F H.toFunctor
  app_ε (X : C) : toTwoSquare.app X ≫ H.ε.app (F.obj X) = F.map (G.ε.app X)
  app_δ (X : C) : toTwoSquare.app X ≫ H.δ.app (F.obj X) =
    F.map (G.δ.app X) ≫ toTwoSquare.app (G.obj X) ≫ H.map (toTwoSquare.app X)

namespace FunctorSquare

variable {G : Comonad C} {H : Comonad D} {F : C ⥤ D}

/-- The component of the given native square. -/
abbrev app (s : FunctorSquare G H F) (X : C) : F.obj (G.obj X) ⟶ H.obj (F.obj X) :=
  s.toTwoSquare.app X

/-- The native naturality equation across the changing category. -/
@[reassoc]
theorem naturality (s : FunctorSquare G H F) {X Y : C} (f : X ⟶ Y) :
    F.map (G.map f) ≫ s.app Y = s.app X ≫ H.map (F.map f) :=
  s.toTwoSquare.naturality f

/-- The component counit equation. -/
@[reassoc]
theorem counit (s : FunctorSquare G H F) (X : C) :
    s.app X ≫ H.ε.app (F.obj X) = F.map (G.ε.app X) :=
  s.app_ε X

/-- The component comultiplication equation. -/
@[reassoc]
theorem comultiplication (s : FunctorSquare G H F) (X : C) :
    s.app X ≫ H.δ.app (F.obj X) =
      F.map (G.δ.app X) ≫ s.app (G.obj X) ≫ H.map (s.app X) :=
  s.app_δ X

/-- The structure laws add no further data to the native square. -/
@[ext]
theorem ext {s t : FunctorSquare G H F} (h : s.toTwoSquare = t.toTwoSquare) : s = t := by
  cases s
  cases t
  cases h
  rfl

/-- Equality of every component identifies the two squares. -/
theorem ext_app {s t : FunctorSquare G H F} (h : ∀ X, s.app X = t.app X) : s = t := by
  apply ext
  apply NatTrans.ext
  funext X
  exact h X

/-- A native comonad morphism is a square over the identity functor. -/
def ofHom {G H : Comonad C} (f : G ⟶ H) : FunctorSquare G H (𝟭 C) where
  toTwoSquare := (Functor.rightUnitor G.toFunctor).hom ≫ f.toNatTrans ≫
    (Functor.leftUnitor H.toFunctor).inv
  app_ε X := by
    change (𝟙 _ ≫ f.app X ≫ 𝟙 _) ≫ H.ε.app X = G.ε.app X
    simpa only [Category.id_comp, Category.comp_id] using f.app_ε X
  app_δ X := by
    change (𝟙 _ ≫ f.app X ≫ 𝟙 _) ≫ H.δ.app X =
      G.δ.app X ≫ (𝟙 _ ≫ f.app (G.obj X) ≫ 𝟙 _) ≫ H.map (𝟙 _ ≫ f.app X ≫ 𝟙 _)
    simpa only [Category.id_comp, Category.comp_id] using f.app_δ X

/-- The identity-functor specialization keeps the native component. -/
@[simp]
theorem ofHom_app {G H : Comonad C} (f : G ⟶ H) (X : C) : (ofHom f).app X = f.app X := by
  simp only [ofHom, app, NatTrans.comp_app, Functor.rightUnitor_hom_app,
    Functor.leftUnitor_inv_app, Category.id_comp, Category.comp_id]

/-- The identity comonad morphism gives the identity square. -/
def id (G : Comonad C) : FunctorSquare G G (𝟭 C) := ofHom (𝟙 G)

/-- The identity square has identity components. -/
@[simp]
theorem id_app (G : Comonad C) (X : C) : (id G).app X = 𝟙 (G.obj X) := by
  rw [id, ofHom_app]
  rfl

section Composition

variable {E : Type uE} [Category.{vE} E] {I : Comonad E} {K : D ⥤ E}

/-- Native vertical composition has the mapped first component followed by the second. -/
theorem vComp_app (s : FunctorSquare G H F) (t : FunctorSquare H I K) (X : C) :
    (TwoSquare.vComp s.toTwoSquare t.toTwoSquare).app X =
      K.map (s.app X) ≫ t.app (F.obj X) := by
  simp only [TwoSquare.vComp, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.comp_id, app]

/-- Native vertical composition preserves the comonad-square laws. -/
def comp (s : FunctorSquare G H F) (t : FunctorSquare H I K) :
    FunctorSquare G I (F ⋙ K) where
  toTwoSquare := TwoSquare.vComp s.toTwoSquare t.toTwoSquare
  app_ε X := by
    calc
      _ = (K.map (s.app X) ≫ t.app (F.obj X)) ≫ I.ε.app (K.obj (F.obj X)) :=
        congrArg (fun f => f ≫ I.ε.app (K.obj (F.obj X))) (vComp_app s t X)
      _ = K.map (s.app X) ≫ (t.app (F.obj X) ≫ I.ε.app (K.obj (F.obj X))) :=
        Category.assoc _ _ _
      _ = K.map (s.app X) ≫ K.map (H.ε.app (F.obj X)) :=
        congrArg (fun f => K.map (s.app X) ≫ f) (t.counit (F.obj X))
      _ = K.map (s.app X ≫ H.ε.app (F.obj X)) := (K.map_comp _ _).symm
      _ = K.map (F.map (G.ε.app X)) := congrArg K.map (s.counit X)
  app_δ X := by
    have hn : K.map (H.map (s.app X)) ≫ t.app (H.obj (F.obj X)) =
        t.app (F.obj (G.obj X)) ≫ I.map (K.map (s.app X)) :=
      t.naturality (s.app X)
    calc
      _ = (K.map (s.app X) ≫ t.app (F.obj X)) ≫ I.δ.app (K.obj (F.obj X)) :=
        congrArg (fun f => f ≫ I.δ.app (K.obj (F.obj X))) (vComp_app s t X)
      _ = K.map (s.app X) ≫ (t.app (F.obj X) ≫ I.δ.app (K.obj (F.obj X))) :=
        Category.assoc _ _ _
      _ = K.map (s.app X) ≫
          (K.map (H.δ.app (F.obj X)) ≫ t.app (H.obj (F.obj X)) ≫ I.map (t.app (F.obj X))) :=
        congrArg (fun f => K.map (s.app X) ≫ f) (t.comultiplication (F.obj X))
      _ = K.map (s.app X ≫ H.δ.app (F.obj X)) ≫
          t.app (H.obj (F.obj X)) ≫ I.map (t.app (F.obj X)) := by
        rw [K.map_comp]
        simp only [Category.assoc]
      _ = K.map (F.map (G.δ.app X) ≫ s.app (G.obj X) ≫ H.map (s.app X)) ≫
          t.app (H.obj (F.obj X)) ≫ I.map (t.app (F.obj X)) :=
        congrArg (fun f => K.map f ≫ t.app (H.obj (F.obj X)) ≫ I.map (t.app (F.obj X)))
          (s.comultiplication X)
      _ = K.map (F.map (G.δ.app X)) ≫ K.map (s.app (G.obj X)) ≫
          K.map (H.map (s.app X)) ≫ t.app (H.obj (F.obj X)) ≫ I.map (t.app (F.obj X)) := by
        simp only [K.map_comp, Category.assoc]
      _ = K.map (F.map (G.δ.app X)) ≫ K.map (s.app (G.obj X)) ≫
          (t.app (F.obj (G.obj X)) ≫ I.map (K.map (s.app X))) ≫ I.map (t.app (F.obj X)) := by
        simpa only [Category.assoc] using
          congrArg (fun f => K.map (F.map (G.δ.app X)) ≫ K.map (s.app (G.obj X)) ≫
            f ≫ I.map (t.app (F.obj X))) hn
      _ = K.map (F.map (G.δ.app X)) ≫
          (K.map (s.app (G.obj X)) ≫ t.app (F.obj (G.obj X))) ≫
            I.map (K.map (s.app X) ≫ t.app (F.obj X)) := by
        simp only [I.map_comp, Category.assoc]
      _ = _ := by simp only [vComp_app]

/-- The composite component is the mapped first square followed by the second. -/
@[simp]
theorem comp_app (s : FunctorSquare G H F) (t : FunctorSquare H I K) (X : C) :
    (comp s t).app X = K.map (s.app X) ≫ t.app (F.obj X) :=
  vComp_app s t X

end Composition

/-- Composing with the identity square retains the component. -/
@[simp]
theorem comp_id_app (s : FunctorSquare G H F) (X : C) : (comp s (id H)).app X = s.app X := by
  rw [comp_app, id_app]
  exact Category.comp_id _

/-- Precomposing by the identity square retains the component. -/
@[simp]
theorem id_comp_app (s : FunctorSquare G H F) (X : C) : (comp (id G) s).app X = s.app X := by
  rw [comp_app, id_app, F.map_id]
  exact Category.id_comp _

section Associativity

variable {E : Type uE} [Category.{vE} E] {Z : Type uZ} [Category.{vZ} Z]
  {I : Comonad E} {J : Comonad Z} {K : D ⥤ E} {Q : E ⥤ Z}

/-- The two native composition paths agree on every component. -/
theorem comp_assoc_app (s : FunctorSquare G H F) (t : FunctorSquare H I K)
    (u : FunctorSquare I J Q) (X : C) :
    (comp (comp s t) u).app X = (comp s (comp t u)).app X := by
  simp only [comp_app, Q.map_comp, Functor.comp_map, Functor.comp_obj, Category.assoc]

end Associativity

/-- Native comonad composition agrees with vertical square composition. -/
theorem ofHom_comp_app {G H I : Comonad C} (f : G ⟶ H) (g : H ⟶ I) (X : C) :
    (ofHom (f ≫ g)).app X = (comp (ofHom f) (ofHom g)).app X := by
  rw [ofHom_app, comp_app, ofHom_app, ofHom_app]
  rfl

end FunctorSquare

end CategoryTheory.Comonad
