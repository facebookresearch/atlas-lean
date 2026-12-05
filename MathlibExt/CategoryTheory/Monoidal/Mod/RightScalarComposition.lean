/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.RightScalarAdjunction
public import MathlibExt.CategoryTheory.Monoidal.Mod.ExtensionOfScalarsCoherence

/-! # Point-set scalar composition through the original right-module wrapper

Both compositors are the canonical compositors at `p.mop` and `q.mop`, whiskered
by the original wrapping and unwrapping functors. No model structure is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

universe u v

namespace CategoryTheory.Mod.RightScalarAdjunction

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction oppositeColimits

private theorem mate_of_unit_square {X Y : Type*} [Category* X] [Category* Y]
    {F F' : X ⥤ Y} {G G' : Y ⥤ X} (j : F ⊣ G) (k : F' ⊣ G')
    (τ : F' ⟶ F) (σ : G ⟶ G')
    (h : ∀ M, j.unit.app M ≫ σ.app (F.obj M) = k.unit.app M ≫ G'.map (τ.app M)) :
    conjugateEquiv j k τ = σ := by
  ext V
  let M := G.obj V
  let f : F.obj M ⟶ V := j.counit.app V
  have hf : j.homEquiv M V f = 𝟙 M :=
    (congrArg (j.homEquiv M V) (j.homEquiv_symm_id V).symm).trans
      (Equiv.apply_symm_apply _ _)
  have test (β : G ⟶ G')
      (hb : j.unit.app M ≫ β.app (F.obj M) = k.unit.app M ≫ G'.map (τ.app M)) :
      β.app V = k.homEquiv M V (τ.app M ≫ f) := by
    have he : j.homEquiv M V f ≫ β.app V = k.homEquiv M V (τ.app M ≫ f) := by
      have hn : G.map f ≫ β.app V = β.app (F.obj M) ≫ G'.map f := β.naturality f
      rw [j.homEquiv_unit, k.homEquiv_unit, G'.map_comp, Category.assoc, hn,
        ← Category.assoc, hb, Category.assoc]
    exact ((congrArg (fun g => g ≫ β.app V) hf).trans (Category.id_comp _)).symm.trans he
  exact (test _ (unit_conjugateEquiv j k τ M)).trans (test σ (h M)).symm

private theorem counit_of_mate {X Y : Type*} [Category* X] [Category* Y]
    {F F' : X ⥤ Y} {G G' : Y ⥤ X} (j : F ⊣ G) (k : F' ⊣ G')
    (τ : F' ⟶ F) (σ : G ⟶ G') (h : conjugateEquiv j k τ = σ) (V : Y) :
    F'.map (σ.app V) ≫ k.counit.app V = τ.app (G.obj V) ≫ j.counit.app V :=
  h ▸ conjugateEquiv_counit j k τ V

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A B T : C} [MonObj A] [MonObj B] [MonObj T]
  (p : A ⟶ B) [IsMonHom p] (q : B ⟶ T) [IsMonHom q]

/-- The original restriction compositor whiskered by the actual wrappers. -/
def restrictionComp : restriction q ⋙ restriction p ≅ restriction (p ≫ q) :=
  Functor.isoWhiskerLeft (wrapper T).inverse
    (Functor.isoWhiskerRight (Mod.restrictScalarsComp p.mop q.mop) (wrapper A).functor)

/-- Both directions retain the original identity carrier map, not an equality of actions. -/
theorem restrictionComp_inv_hom (V : RightCarrier T) :
    ((restrictionComp p q).inv.app V).hom = 𝟙 V.X := rfl

/-- The whole compositor square on any original module map, read on its actual carrier. -/
theorem restrictionComp_map_hom {V V' : RightCarrier T} (f : V ⟶ V') :
    (((restriction q ⋙ restriction p).map f) ≫ (restrictionComp p q).hom.app V').hom = f.hom ∧
    ((restrictionComp p q).hom.app V ≫ (restriction (p ≫ q)).map f).hom = f.hom := by
  change (f.hom ≫ 𝟙 V'.X = f.hom) ∧ (𝟙 V.X ≫ f.hom = f.hom)
  exact ⟨Category.comp_id _, Category.id_comp _⟩

variable [HasColimitsOfSize.{0, 0} (RightCarrier B)]
  [HasColimitsOfSize.{0, 0} (RightCarrier T)]

/-- Whisker the actual canonical induction compositor through the original wrappers. -/
def inductionComp : induction p ⋙ induction q ≅ induction (p ≫ q) :=
  Functor.isoWhiskerLeft (wrapper A).inverse
    (Functor.isoWhiskerRight (Mod.extendScalarsComp p.mop q.mop) (wrapper T).functor)

/-- The entire composite-induction naturality square is the unwrapped canonical square,
including its action on an arbitrary original module morphism. -/
theorem inductionComp_naturality_unwrap {M N : RightCarrier A} (f : M ⟶ N) :
    (induction p ⋙ induction q).map f ≫ (inductionComp p q).hom.app N =
      (inductionComp p q).hom.app M ≫ (induction (p ≫ q)).map f := by
  let E := (wrapper T).functor
  let g := (wrapper A).inverse.map f
  let τ := (Mod.extendScalarsComp p.mop q.mop).hom
  let F := Mod.extendScalars p.mop ⋙ Mod.extendScalars q.mop
  let G := Mod.extendScalars (p ≫ q).mop
  let N' := (wrapper A).inverse.obj N
  let M' := (wrapper A).inverse.obj M
  change E.map (F.map g) ≫ E.map (τ.app N') = E.map (τ.app M') ≫ E.map (G.map g)
  exact (E.map_comp _ _).symm.trans ((E.congr_map (τ.naturality g)).trans (E.map_comp _ _))

/-- The point-set compositor takes both original quotient generators to the direct one. -/
theorem inductionComp_generator (M : RightCarrier A) :
    ((adjunction p).unit.app M).hom ≫
      ((adjunction q).unit.app ((induction p).obj M)).hom ≫ ((inductionComp p q).hom.app M).hom =
        ((adjunction (p ≫ q)).unit.app M).hom := by
  let X := (wrapper A).inverse.obj M
  let Y := (Mod.extendScalars p.mop).obj X
  let z := ((inductionComp p q).hom.app M).hom
  let g := (ExtensionOfScalars.generator p.mop X).unmop
  let h := (ExtensionOfScalars.generator q.mop Y).unmop
  let k := (ExtensionOfScalars.generator (p ≫ q).mop X).unmop
  have hu : ((adjunction p).unit.app M).hom = g := unit_hom p M
  have hv : ((adjunction q).unit.app ((induction p).obj M)).hom = h :=
    unit_hom q ((induction p).obj M)
  have hw : ((adjunction (p ≫ q)).unit.app M).hom = k := unit_hom (p ≫ q) M
  have hgen : g ≫ h ≫ z = k := congrArg Quiver.Hom.unmop
    (ExtensionOfScalars.extendScalarsComp_generator p.mop q.mop X)
  exact (congrArg₂ (fun x y => x ≫ y ≫ z) hu hv).trans (hgen.trans hw.symm)

/-- The full mate unit equation uses the original units with the two actual compositors. -/
theorem composition_unit (M : RightCarrier A) :
    (adjunction (p ≫ q)).unit.app M ≫
        (restrictionComp p q).inv.app ((induction (p ≫ q)).obj M) =
      ((adjunction p).comp (adjunction q)).unit.app M ≫
        (restriction q ⋙ restriction p).map ((inductionComp p q).hom.app M) := by
  rw [Adjunction.comp_unit_app]
  apply Mod.hom_ext
  let u := ((adjunction p).unit.app M).hom
  let v := ((adjunction q).unit.app ((induction p).obj M)).hom
  let z := ((inductionComp p q).hom.app M).hom
  let w := ((adjunction (p ≫ q)).unit.app M).hom
  change w ≫ 𝟙 _ = (u ≫ v) ≫ z
  exact (Category.comp_id _).trans
    ((inductionComp_generator p q M).symm.trans (Category.assoc u v z).symm)

/-- This is the actual mate of the original restriction compositor, not an independent iso. -/
theorem composition_mate :
    conjugateEquiv (adjunction (p ≫ q)) ((adjunction p).comp (adjunction q))
        (inductionComp p q).hom = (restrictionComp p q).inv :=
  mate_of_unit_square _ _ _ _ (composition_unit p q)

/-- The other mate equation uses the original composed counit, with no replacement. -/
theorem composition_counit (V : RightCarrier T) :
    (induction p ⋙ induction q).map ((restrictionComp p q).inv.app V) ≫
        ((adjunction p).comp (adjunction q)).counit.app V =
      (inductionComp p q).hom.app ((restriction (p ≫ q)).obj V) ≫
        (adjunction (p ≫ q)).counit.app V :=
  counit_of_mate _ _ _ _ (composition_mate p q) V

end CategoryTheory.Mod.RightScalarAdjunction
