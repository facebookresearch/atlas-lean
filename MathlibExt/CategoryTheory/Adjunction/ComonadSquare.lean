/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.FunctorSquare
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The comonad square of an adjunction square

Let `L ⊣ R` and `L' ⊣ R'` be adjunctions on independently sized categories. A left square
`K ⋙ L' ≅ L ⋙ F` has the native right mate `R ⋙ K ⟶ F ⋙ R'`. The inverse left square
followed by the mapped right mate gives a comonad square `G ⋙ F ⟶ F ⋙ H`.

Its counit and comultiplication laws follow from the native mates equations. Only the left
square is invertible; the right mate and the resulting comonad comparison may have kernels.
-/

@[expose] public section

noncomputable section

universe uC vC uD vD uC' vC' uD' vD' uC'' vC'' uD'' vD''

namespace CategoryTheory.Adjunction.ComonadSquare

open CategoryTheory

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {C' : Type uC'} [Category.{vC'} C'] {D' : Type uD'} [Category.{vD'} D']
  {L : D ⥤ C} {R : C ⥤ D} {L' : D' ⥤ C'} {R' : C' ⥤ D'}
  {F : C ⥤ C'} {K : D ⥤ D'} (a : L ⊣ R) (b : L' ⊣ R')

/-- The native mate of the given left square. -/
def rightMate (e : K ⋙ L' ≅ L ⋙ F) : R ⋙ K ⟶ F ⋙ R' :=
  mateEquiv a b e.hom

/-- The actual unit/counit formula of the native right mate. -/
theorem rightMate_app (e : K ⋙ L' ≅ L ⋙ F) (X : C) :
    (rightMate a b e).app X = b.unit.app (K.obj (R.obj X)) ≫
      R'.map (e.hom.app (R.obj X)) ≫ R'.map (F.map (a.counit.app X)) := by
  simp only [rightMate, mateEquiv, Equiv.coe_fn_mk, NatTrans.comp_app,
    Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, Category.id_comp, Category.comp_id]

/-- The native mate counit equation retains the supplied left-square component. -/
@[reassoc]
theorem rightMate_counit (e : K ⋙ L' ≅ L ⋙ F) (X : C) :
    L'.map ((rightMate a b e).app X) ≫ b.counit.app (F.obj X) =
      e.hom.app (R.obj X) ≫ F.map (a.counit.app X) :=
  mateEquiv_counit a b e.hom X

/-- The native mate unit equation uses the actual two adjunction units. -/
@[reassoc]
theorem rightMate_unit (e : K ⋙ L' ≅ L ⋙ F) (Y : D) :
    K.map (a.unit.app Y) ≫ (rightMate a b e).app (L.obj Y) =
      b.unit.app (K.obj Y) ≫ R'.map (e.hom.app Y) :=
  unit_mateEquiv a b e.hom Y

/-- Cancelling the given left iso expresses the target unit without cancelling the mate. -/
@[reassoc]
theorem rightMate_unit_cancel (e : K ⋙ L' ≅ L ⋙ F) (Y : D) :
    K.map (a.unit.app Y) ≫ (rightMate a b e).app (L.obj Y) ≫ R'.map (e.inv.app Y) =
      b.unit.app (K.obj Y) := by
  calc
    _ = (K.map (a.unit.app Y) ≫ (rightMate a b e).app (L.obj Y)) ≫
        R'.map (e.inv.app Y) := (Category.assoc _ _ _).symm
    _ = (b.unit.app (K.obj Y) ≫ R'.map (e.hom.app Y)) ≫ R'.map (e.inv.app Y) :=
      congrArg (fun f => f ≫ R'.map (e.inv.app Y)) (rightMate_unit a b e Y)
    _ = b.unit.app (K.obj Y) ≫ R'.map (e.hom.app Y ≫ e.inv.app Y) := by
      rw [R'.map_comp]
      exact Category.assoc _ _ _
    _ = b.unit.app (K.obj Y) ≫ R'.map (𝟙 (K.obj Y)) :=
      congrArg (fun f => b.unit.app (K.obj Y) ≫ R'.map f) (e.hom_inv_id_app Y)
    _ = b.unit.app (K.obj Y) := by rw [R'.map_id, Category.comp_id]

/-- The inverse left square and its native right mate form the underlying comonad square. -/
def square (e : K ⋙ L' ≅ L ⋙ F) :
    TwoSquare a.toComonad.toFunctor F F b.toComonad.toFunctor :=
  (Functor.associator R L F).hom ≫ Functor.whiskerLeft R e.inv ≫
    (Functor.associator R K L').inv ≫ Functor.whiskerRight (rightMate a b e) L' ≫
      (Functor.associator F R' L').hom

/-- Its component is the given inverse square followed by the mapped mate. -/
@[simp]
theorem square_app (e : K ⋙ L' ≅ L ⋙ F) (X : C) :
    (square a b e).app X = e.inv.app (R.obj X) ≫ L'.map ((rightMate a b e).app X) := by
  change ((Functor.associator R L F).hom ≫ Functor.whiskerLeft R e.inv ≫
    (Functor.associator R K L').inv ≫ Functor.whiskerRight (rightMate a b e) L' ≫
      (Functor.associator F R' L').hom).app X = _
  simp only [NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp, Category.comp_id]

/-- The native mate counit equation proves the comonad counit square. -/
@[reassoc]
theorem square_counit (e : K ⋙ L' ≅ L ⋙ F) (X : C) :
    (square a b e).app X ≫ b.counit.app (F.obj X) = F.map (a.counit.app X) := by
  calc
    _ = (e.inv.app (R.obj X) ≫ L'.map ((rightMate a b e).app X)) ≫
        b.counit.app (F.obj X) :=
      congrArg (fun f => f ≫ b.counit.app (F.obj X)) (square_app a b e X)
    _ = e.inv.app (R.obj X) ≫
        (L'.map ((rightMate a b e).app X) ≫ b.counit.app (F.obj X)) :=
      Category.assoc _ _ _
    _ = e.inv.app (R.obj X) ≫ (e.hom.app (R.obj X) ≫ F.map (a.counit.app X)) :=
      congrArg (fun f => e.inv.app (R.obj X) ≫ f) (rightMate_counit a b e X)
    _ = (e.inv.app (R.obj X) ≫ e.hom.app (R.obj X)) ≫ F.map (a.counit.app X) :=
      (Category.assoc _ _ _).symm
    _ = 𝟙 _ ≫ F.map (a.counit.app X) :=
      congrArg (fun f => f ≫ F.map (a.counit.app X)) (e.inv_hom_id_app (R.obj X))
    _ = F.map (a.counit.app X) := Category.id_comp _

/-- The actual unit square and naturality prove the comultiplication square. -/
@[reassoc]
theorem square_comultiplication (e : K ⋙ L' ≅ L ⋙ F) (X : C) :
    (square a b e).app X ≫ b.toComonad.δ.app (F.obj X) =
      F.map (a.toComonad.δ.app X) ≫ (square a b e).app (a.toComonad.obj X) ≫
        b.toComonad.map ((square a b e).app X) := by
  let β := rightMate a b e
  let d := R.obj X
  have hu : K.map (a.unit.app d) ≫ β.app (L.obj d) ≫ R'.map (e.inv.app d) =
      b.unit.app (K.obj d) :=
    rightMate_unit_cancel a b e d
  have hb : β.app X ≫ b.unit.app (R'.obj (F.obj X)) =
      b.unit.app (K.obj d) ≫ R'.map (L'.map (β.app X)) :=
    (b.unit_naturality (β.app X)).symm
  have he : e.inv.app d ≫ L'.map (K.map (a.unit.app d)) =
      F.map (L.map (a.unit.app d)) ≫ e.inv.app (R.obj (L.obj d)) :=
    (e.inv.naturality (a.unit.app d)).symm
  have h : (e.inv.app d ≫ L'.map (β.app X)) ≫
      L'.map (b.unit.app (R'.obj (F.obj X))) =
      F.map (L.map (a.unit.app d)) ≫
        (e.inv.app (R.obj (L.obj d)) ≫ L'.map (β.app (L.obj d))) ≫
          L'.map (R'.map (e.inv.app d ≫ L'.map (β.app X))) := by
    calc
      _ = e.inv.app d ≫ L'.map (β.app X ≫ b.unit.app (R'.obj (F.obj X))) := by
        rw [L'.map_comp]
        exact Category.assoc _ _ _
      _ = e.inv.app d ≫ L'.map (b.unit.app (K.obj d) ≫ R'.map (L'.map (β.app X))) :=
        congrArg (fun f => e.inv.app d ≫ L'.map f) hb
      _ = e.inv.app d ≫ L'.map (b.unit.app (K.obj d)) ≫
          L'.map (R'.map (L'.map (β.app X))) := by
        simp only [L'.map_comp, Category.assoc]
      _ = e.inv.app d ≫
          L'.map (K.map (a.unit.app d) ≫ β.app (L.obj d) ≫ R'.map (e.inv.app d)) ≫
            L'.map (R'.map (L'.map (β.app X))) :=
        congrArg (fun f => e.inv.app d ≫ L'.map f ≫ L'.map (R'.map (L'.map (β.app X))))
          hu.symm
      _ = (e.inv.app d ≫ L'.map (K.map (a.unit.app d))) ≫ L'.map (β.app (L.obj d)) ≫
          L'.map (R'.map (e.inv.app d)) ≫ L'.map (R'.map (L'.map (β.app X))) := by
        simp only [L'.map_comp, Category.assoc]
      _ = (F.map (L.map (a.unit.app d)) ≫ e.inv.app (R.obj (L.obj d))) ≫
          L'.map (β.app (L.obj d)) ≫ L'.map (R'.map (e.inv.app d)) ≫
            L'.map (R'.map (L'.map (β.app X))) :=
        congrArg (fun f => f ≫ L'.map (β.app (L.obj d)) ≫ L'.map (R'.map (e.inv.app d)) ≫
          L'.map (R'.map (L'.map (β.app X)))) he
      _ = _ := by simp only [R'.map_comp, L'.map_comp, Category.assoc]
  change (square a b e).app X ≫ L'.map (b.unit.app (R'.obj (F.obj X))) =
    F.map (L.map (a.unit.app d)) ≫ (square a b e).app (L.obj d) ≫
      L'.map (R'.map ((square a b e).app X))
  have hX := square_app a b e X
  have hG := square_app a b e (L.obj d)
  exact ((congrArg (fun f => f ≫ L'.map (b.unit.app (R'.obj (F.obj X)))) hX).trans h).trans
    ((congrArg (fun f => F.map (L.map (a.unit.app d)) ≫ f ≫
      L'.map (R'.map ((square a b e).app X))) hG).trans
      (congrArg (fun f => F.map (L.map (a.unit.app d)) ≫
        (e.inv.app (R.obj (L.obj d)) ≫ L'.map (β.app (L.obj d))) ≫
          L'.map (R'.map f)) hX)).symm

/-- The lawful comonad square induced by the actual adjunction square. -/
def functorSquare (e : K ⋙ L' ≅ L ⋙ F) :
    Comonad.FunctorSquare a.toComonad b.toComonad F where
  toTwoSquare := square a b e
  app_ε := square_counit a b e
  app_δ := square_comultiplication a b e

/-- The induced lawful square retains the actual inverse-left/mate component. -/
@[simp]
theorem functorSquare_app (e : K ⋙ L' ≅ L ⋙ F) (X : C) :
    (functorSquare a b e).app X = e.inv.app (R.obj X) ≫ L'.map ((rightMate a b e).app X) :=
  square_app a b e X

section Identity

/-- The native unitors give the identity left square. -/
def identityLeftSquare (L : D ⥤ C) : (𝟭 D) ⋙ L ≅ L ⋙ (𝟭 C) :=
  Functor.leftUnitor L ≪≫ (Functor.rightUnitor L).symm

/-- The forward identity left square has identity components. -/
@[simp]
theorem identityLeftSquare_hom_app (L : D ⥤ C) (Y : D) :
    (identityLeftSquare L).hom.app Y = 𝟙 (L.obj Y) := by
  simp only [identityLeftSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Category.comp_id]

/-- The inverse identity left square has identity components. -/
@[simp]
theorem identityLeftSquare_inv_app (L : D ⥤ C) (Y : D) :
    (identityLeftSquare L).inv.app Y = 𝟙 (L.obj Y) := by
  simp only [identityLeftSquare, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app, Category.comp_id]

/-- The right triangle identity computes the mate of the identity left square. -/
@[simp]
theorem rightMate_identity_app (X : C) :
    (rightMate a a (identityLeftSquare L)).app X = 𝟙 (R.obj X) := by
  have h := rightMate_app a a (identityLeftSquare L) X
  have h' : (rightMate a a (identityLeftSquare L)).app X =
      a.unit.app (R.obj X) ≫ R.map (a.counit.app X) := by
    simpa only [Functor.id_obj, Functor.id_map, identityLeftSquare_hom_app,
      R.map_id, Category.id_comp] using h
  exact h'.trans (a.right_triangle_components X)

/-- The identity adjunction square gives the actual identity comonad component. -/
@[simp]
theorem functorSquare_identity_app (X : C) :
    (functorSquare a a (identityLeftSquare L)).app X = 𝟙 (a.toComonad.obj X) := by
  calc
    _ = (identityLeftSquare L).inv.app (R.obj X) ≫
        L.map ((rightMate a a (identityLeftSquare L)).app X) :=
      functorSquare_app a a (identityLeftSquare L) X
    _ = 𝟙 (L.obj (R.obj X)) ≫ L.map (𝟙 (R.obj X)) :=
      (congrArg (fun f => f ≫ L.map ((rightMate a a (identityLeftSquare L)).app X))
        (identityLeftSquare_inv_app L (R.obj X))).trans
        (congrArg (fun f => 𝟙 (L.obj (R.obj X)) ≫ L.map f) (rightMate_identity_app a X))
    _ = 𝟙 (L.obj (R.obj X)) := by rw [L.map_id]; exact Category.comp_id _

/-- The identity adjunction square is the lawful identity functor square. -/
theorem functorSquare_identity :
    functorSquare a a (identityLeftSquare L) = Comonad.FunctorSquare.id a.toComonad := by
  apply Comonad.FunctorSquare.ext_app
  intro X
  exact (functorSquare_identity_app a X).trans (Comonad.FunctorSquare.id_app _ X).symm

end Identity

section Composition

variable {C'' : Type uC''} [Category.{vC''} C''] {D'' : Type uD''} [Category.{vD''} D'']
  {L'' : D'' ⥤ C''} {R'' : C'' ⥤ D''} {F' : C' ⥤ C''} {K' : D' ⥤ D''}
  (c : L'' ⊣ R'')

/-- The native horizontal composite of the two invertible left squares. -/
def leftSquareComp (e : K ⋙ L' ≅ L ⋙ F) (e' : K' ⋙ L'' ≅ L' ⋙ F') :
    (K ⋙ K') ⋙ L'' ≅ L ⋙ (F ⋙ F') :=
  Functor.associator K K' L'' ≪≫ Functor.isoWhiskerLeft K e' ≪≫
    (Functor.associator K L' F').symm ≪≫ Functor.isoWhiskerRight e F' ≪≫
      Functor.associator L F F'

/-- Its forward transformation is exactly native horizontal square composition. -/
theorem leftSquareComp_hom (e : K ⋙ L' ≅ L ⋙ F) (e' : K' ⋙ L'' ≅ L' ⋙ F') :
    (leftSquareComp e e').hom = TwoSquare.hComp e.hom e'.hom := rfl

/-- The inverse component reverses the two actual left-square components. -/
@[simp]
theorem leftSquareComp_inv_app (e : K ⋙ L' ≅ L ⋙ F) (e' : K' ⋙ L'' ≅ L' ⋙ F') (Y : D) :
    (leftSquareComp e e').inv.app Y = F'.map (e.inv.app Y) ≫ e'.inv.app (K.obj Y) := by
  simp only [leftSquareComp, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Category.id_comp, Category.comp_id]

/-- Native mates send the composite left square to the composite right square. -/
theorem rightMate_leftSquareComp (e : K ⋙ L' ≅ L ⋙ F) (e' : K' ⋙ L'' ≅ L' ⋙ F') :
    rightMate a c (leftSquareComp e e') =
      TwoSquare.vComp (rightMate a b e) (rightMate b c e') := by
  change mateEquiv a c (TwoSquare.hComp e.hom e'.hom) = _
  exact mateEquiv_vcomp a b c e.hom e'.hom

/-- The composite right mate retains the mapped first mate followed by the second. -/
@[simp]
theorem rightMate_leftSquareComp_app
    (e : K ⋙ L' ≅ L ⋙ F) (e' : K' ⋙ L'' ≅ L' ⋙ F') (X : C) :
    (rightMate a c (leftSquareComp e e')).app X =
      K'.map ((rightMate a b e).app X) ≫ (rightMate b c e').app (F.obj X) := by
  have h := congrArg (fun f => f.app X) (rightMate_leftSquareComp a b c e e')
  simpa only [TwoSquare.vComp, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.comp_id] using h

/-- The adjunction-derived comparison commutes with composition across the categories. -/
theorem functorSquare_leftSquareComp_app
    (e : K ⋙ L' ≅ L ⋙ F) (e' : K' ⋙ L'' ≅ L' ⋙ F') (X : C) :
    (functorSquare a c (leftSquareComp e e')).app X =
      F'.map ((functorSquare a b e).app X) ≫ (functorSquare b c e').app (F.obj X) := by
  let β := rightMate a b e
  let β' := rightMate b c e'
  have hn : e'.inv.app (K.obj (R.obj X)) ≫ L''.map (K'.map (β.app X)) =
      F'.map (L'.map (β.app X)) ≫ e'.inv.app (R'.obj (F.obj X)) :=
    (e'.inv.naturality (β.app X)).symm
  calc
    _ = (leftSquareComp e e').inv.app (R.obj X) ≫
        L''.map ((rightMate a c (leftSquareComp e e')).app X) :=
      functorSquare_app a c (leftSquareComp e e') X
    _ = (F'.map (e.inv.app (R.obj X)) ≫ e'.inv.app (K.obj (R.obj X))) ≫
        L''.map (K'.map (β.app X) ≫ β'.app (F.obj X)) :=
      (congrArg (fun f => f ≫ L''.map ((rightMate a c (leftSquareComp e e')).app X))
        (leftSquareComp_inv_app e e' (R.obj X))).trans
        (congrArg (fun f =>
          (F'.map (e.inv.app (R.obj X)) ≫ e'.inv.app (K.obj (R.obj X))) ≫ L''.map f)
          (rightMate_leftSquareComp_app a b c e e' X))
    _ = F'.map (e.inv.app (R.obj X)) ≫
        (e'.inv.app (K.obj (R.obj X)) ≫ L''.map (K'.map (β.app X))) ≫
          L''.map (β'.app (F.obj X)) := by
      simp only [L''.map_comp, Category.assoc]
    _ = F'.map (e.inv.app (R.obj X)) ≫
        (F'.map (L'.map (β.app X)) ≫ e'.inv.app (R'.obj (F.obj X))) ≫
          L''.map (β'.app (F.obj X)) :=
      congrArg (fun f => F'.map (e.inv.app (R.obj X)) ≫ f ≫
        L''.map (β'.app (F.obj X))) hn
    _ = F'.map (e.inv.app (R.obj X) ≫ L'.map (β.app X)) ≫
        (e'.inv.app (R'.obj (F.obj X)) ≫ L''.map (β'.app (F.obj X))) := by
      simp only [F'.map_comp, Category.assoc]
    _ = _ :=
      ((congrArg (fun f => F'.map ((functorSquare a b e).app X) ≫ f)
        (functorSquare_app b c e' (F.obj X))).trans
        (congrArg (fun f => F'.map f ≫
          (e'.inv.app (R'.obj (F.obj X)) ≫ L''.map (β'.app (F.obj X))))
          (functorSquare_app a b e X))).symm

/-- Composition of the given adjunction squares agrees with the lawful square composition. -/
theorem functorSquare_leftSquareComp
    (e : K ⋙ L' ≅ L ⋙ F) (e' : K' ⋙ L'' ≅ L' ⋙ F') :
    functorSquare a c (leftSquareComp e e') =
      Comonad.FunctorSquare.comp (functorSquare a b e) (functorSquare b c e') := by
  apply Comonad.FunctorSquare.ext_app
  intro X
  exact (functorSquare_leftSquareComp_app a b c e e' X).trans
    (Comonad.FunctorSquare.comp_app _ _ X).symm

end Composition

end CategoryTheory.Adjunction.ComonadSquare
