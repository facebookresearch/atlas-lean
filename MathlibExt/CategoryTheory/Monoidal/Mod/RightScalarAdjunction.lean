/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.RightModuleFree
public import MathlibExt.CategoryTheory.Monoidal.Mod.ExtensionOfScalars

/-! # Scalar extension through the original monoidal-opposite wrapper

The two wrapper adjunctions surround the canonical balanced adjunction at `p.mop`.
These are point-set module categories, with no model or commutative scalar assumption.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

universe u v

namespace CategoryTheory.Mod.RightScalarAdjunction

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The actual left-action presentation in the monoidal opposite. -/
abbrev OppositeCarrier (S : C) [MonObj S] := Mod Cᴹᵒᵖ (mop S)

/-- The actual right-action presentation from the public wrapper. -/
abbrev RightCarrier (S : C) [MonObj S] := RightModuleFree.Carrier S

/-- The original public monoidal-opposite wrapper, not a same-scalar conversion. -/
abbrev wrapper (S : C) [MonObj S] := RightModuleFree.moduleEquivalence S

variable {A B : C} [MonObj A] [MonObj B] (p : A ⟶ B) [IsMonHom p]

/-- Right restriction is `Mod.comap` along the exact `p.mop`, through the two wrappers. -/
def restriction : RightCarrier B ⥤ RightCarrier A :=
  (wrapper B).inverse ⋙ Mod.comap p.mop ⋙ (wrapper A).functor

/-- The restricted right action is the actual precomposition by the right tensor of `p`. -/
theorem restriction_action (M : RightCarrier B) :
    ModObj.smul (M := mop A) (X := ((restriction p).obj M).X) =
      (M.X ◁ p) ≫ ModObj.smul (M := mop B) (X := M.X) := rfl

/-- Restriction retains the underlying arrow of every original module morphism. -/
theorem restriction_map {M N : RightCarrier B} (f : M ⟶ N) :
    ((restriction p).map f).hom = f.hom := rfl

/-- The exact restriction square unwraps the whole module and its action. -/
theorem restriction_unwrap : Mod.comap p.mop ⋙ (wrapper A).functor =
    (wrapper B).functor ⋙ restriction p := rfl

variable [HasColimitsOfSize.{0, 0} (RightCarrier B)]

local instance oppositeColimits : HasColimitsOfSize.{0, 0} (OppositeCarrier B) := by
  let _ : CreatesColimitsOfSize.{0, 0} (wrapper B).functor :=
    Functor.createsColimitsOfIsEquivalence (wrapper B).functor
  exact hasColimits_of_hasColimits_createsColimits (wrapper B).functor

/-- The canonical balanced adjunction at the actual opposite scalar `p.mop`. -/
abbrev oppositeAdjunction := Mod.extendRestrictScalarsAdj p.mop

/-- Right induction is the original balanced induction through the two actual wrappers. -/
def induction : RightCarrier A ⥤ RightCarrier B :=
  (wrapper A).inverse ⋙ Mod.extendScalars p.mop ⋙ (wrapper B).functor

/-- The chosen unit and counit come from the three actual adjunctions. -/
def adjunction : induction p ⊣ restriction p :=
  (((wrapper A).symm.toAdjunction).comp (oppositeAdjunction p)).comp (wrapper B).toAdjunction

/-- The exact induction square unwraps the original opposite balanced functor. -/
theorem induction_unwrap : Mod.extendScalars p.mop ⋙ (wrapper B).functor =
    (wrapper A).functor ⋙ induction p := rfl

/-- The literal balanced quotient leg, unwrapped from the original opposite induction. -/
def quotient (M : RightCarrier A) : (RightModuleFree.functor B).obj M.X ⟶ (induction p).obj M :=
  (wrapper B).functor.map (ExtensionOfScalars.π p.mop ((wrapper A).inverse.obj M))

/-- On every original module arrow, the exact induced map satisfies the original balanced
quotient equation as an equality of entire module morphisms. -/
theorem induction_map_quotient {M N : RightCarrier A} (f : M ⟶ N) :
    quotient p M ≫ (induction p).map f = (RightModuleFree.functor B).map f.hom ≫ quotient p N := by
  let E := (wrapper B).functor
  let g := (wrapper A).inverse.map f
  have h := ExtensionOfScalars.π_extendScalars_map p.mop g
  exact (E.map_comp _ _).symm.trans ((E.congr_map h).trans (E.map_comp _ _))

/-- The original unit is the whole unwrapped canonical unit at an opposite module. -/
theorem unit_unwrap (M : OppositeCarrier A) :
    (adjunction p).unit.app ((wrapper A).functor.obj M) =
      (wrapper A).functor.map ((oppositeAdjunction p).unit.app M) := by
  change ((((wrapper A).symm.toAdjunction).comp (oppositeAdjunction p)).comp
    (wrapper B).toAdjunction).unit.app ((wrapper A).functor.obj M) = _
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app]
  apply Mod.hom_ext
  let u := ((oppositeAdjunction p).unit.app M).hom.unmop
  change (𝟙 _ ≫ u) ≫ 𝟙 _ = u
  exact (Category.comp_id _).trans (Category.id_comp _)

/-- The original counit is the whole unwrapped canonical counit at an opposite module. -/
theorem counit_unwrap (V : OppositeCarrier B) :
    (adjunction p).counit.app ((wrapper B).functor.obj V) =
      (wrapper B).functor.map ((oppositeAdjunction p).counit.app V) := by
  change ((((wrapper A).symm.toAdjunction).comp (oppositeAdjunction p)).comp
    (wrapper B).toAdjunction).counit.app ((wrapper B).functor.obj V) = _
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app]
  apply Mod.hom_ext
  let F := Mod.extendScalars p.mop
  let X := (Mod.comap p.mop).obj V
  let g := ((oppositeAdjunction p).counit.app V).hom.unmop
  change ((F.map (𝟙 X)).hom.unmop ≫ g) ≫ 𝟙 _ = g
  have hid : (F.map (𝟙 X)).hom.unmop = 𝟙 (unmop (F.obj X).X) :=
    congrArg (fun k : F.obj X ⟶ F.obj X => k.hom.unmop) (F.map_id X)
  exact (Category.comp_id _).trans ((congrArg (fun k => k ≫ g) hid).trans (Category.id_comp _))

/-- At an arbitrary right module, the unit is the original opposite quotient generator. -/
theorem unit_hom (M : RightCarrier A) :
    ((adjunction p).unit.app M).hom =
      (ExtensionOfScalars.generator p.mop ((wrapper A).inverse.obj M)).unmop := by
  let X := (wrapper A).inverse.obj M
  have h := congrArg (fun k => k.hom) (unit_unwrap p X)
  exact h.trans (congrArg Quiver.Hom.unmop (ExtensionOfScalars.unit_hom p.mop X))

/-- At an arbitrary right module, the counit descends the original free counit through the
literal balanced quotient; this equality is a whole module morphism equation. -/
theorem counit_quotient (V : RightCarrier B) :
    quotient p ((restriction p).obj V) ≫ (adjunction p).counit.app V =
      (wrapper B).functor.map ((MathlibExt.SpectraSource.freeModAdjunction (mop B)).counit.app
        ((wrapper B).inverse.obj V)) := by
  let E := (wrapper B).functor
  let Y := (wrapper B).inverse.obj V
  let f := ExtensionOfScalars.π p.mop ((Mod.comap p.mop).obj Y)
  let g := (oppositeAdjunction p).counit.app Y
  have h := counit_unwrap p Y
  change E.map f ≫ (adjunction p).counit.app V = _
  exact (congrArg (fun k => E.map f ≫ k) h).trans
    ((E.map_comp f g).symm.trans (E.congr_map (ExtensionOfScalars.π_counit p.mop Y)))

end CategoryTheory.Mod.RightScalarAdjunction
