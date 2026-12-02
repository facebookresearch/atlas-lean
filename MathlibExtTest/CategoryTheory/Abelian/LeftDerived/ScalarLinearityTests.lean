/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Logic.Small.Defs
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Linear
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Scalar action on derived functors across module universes

The generic examples use independent source and target module universes and check the
inferred linearity instance, its action on arbitrary morphisms, and the linear map on natural
transformations. The source has projective resolutions; no exactness of the input functor is
assumed for these assertions.

The concrete functor lifts rational modules from universe zero to universe one. Its degree-zero
derived functor has a class represented by `3`. The derived image of twice the identity is
represented by `6`, and the derived natural transformation twice the identity acts the same way.
The class and its doubled image are nonzero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.LeftDerivedScalarLinearity

section IndependentUniverses

universe u v w

variable (R : Type u) [CommRing R] [Small.{v} R]
  (F G : ModuleCat.{v} R ⥤ ModuleCat.{w} R)
  [F.Additive] [G.Additive]

example : (projectiveResolutions (ModuleCat.{v} R)).Linear R := inferInstance

example {X Y : ModuleCat.{v} R} (f : X ⟶ Y) (r : R) :
    (projectiveResolutions (ModuleCat.{v} R)).map (r • f) =
      r • (projectiveResolutions (ModuleCat.{v} R)).map f :=
  (projectiveResolutions (ModuleCat.{v} R)).map_smul r f

variable [F.Linear R] in
example (n : ℕ) : (F.leftDerived n).Linear R := inferInstance

variable [F.Linear R] in
example (n : ℕ) {X Y : ModuleCat.{v} R} (f : X ⟶ Y) (r : R) :
    (F.leftDerived n).map (r • f) = r • (F.leftDerived n).map f :=
  (F.leftDerived n).map_smul r f

example (n : ℕ) (r : R) (α : F ⟶ G) :
    NatTrans.leftDerived (r • α) n = r • NatTrans.leftDerived α n :=
  NatTrans.leftDerived_smul R r α n

example (n : ℕ) (r : R) (α : F ⟶ G) :
    NatTrans.leftDerivedHomLinearMap R (F := F) (G := G) n (r • α) =
      r • NatTrans.leftDerivedHomLinearMap R (F := F) (G := G) n α :=
  (NatTrans.leftDerivedHomLinearMap R (F := F) (G := G) n).map_smul r α

end IndependentUniverses

private abbrev C := ModuleCat.{0} ℚ
private abbrev D := ModuleCat.{1} ℚ
private abbrev V : C := ModuleCat.of ℚ ℚ
private abbrev F : C ⥤ D := ModuleCat.uliftFunctor.{1, 0} ℚ
private abbrev LF : C ⥤ D := F.leftDerived 0
private abbrev e : LF ≅ F := F.leftDerivedZeroIsoSelf

private def x : LF.obj V := (e.inv.app V).hom (ULift.up (3 : ℚ))

private lemma class_value : (e.hom.app V).hom x = ULift.up (3 : ℚ) := by
  have h := e.inv_hom_id_app V
  have hPoint := congrArg
    (fun f : F.obj V ⟶ F.obj V => f.hom (ULift.up (3 : ℚ))) h
  have hComp : (e.hom.app V).hom x =
      (e.inv.app V ≫ e.hom.app V).hom (ULift.up (3 : ℚ)) := rfl
  exact hComp.trans (hPoint.trans (ModuleCat.id_apply (F.obj V) (ULift.up (3 : ℚ))))

example : LF.Linear ℚ := inferInstance

example : x ≠ 0 := by
  intro h
  have hv := class_value
  rw [h, map_zero] at hv
  have hq := congrArg ULift.down hv
  exact (by decide : (0 : ℚ) ≠ 3) hq

example : (e.hom.app V).hom ((LF.map ((2 : ℚ) • 𝟙 V)).hom x) =
    ULift.up (6 : ℚ) := by
  have hn := e.hom.naturality ((2 : ℚ) • 𝟙 V)
  have he := congrArg (fun f : LF.obj V ⟶ F.obj V => f.hom x) hn
  have hleft : ((LF.map ((2 : ℚ) • 𝟙 V)) ≫ e.hom.app V).hom x =
      (e.hom.app V).hom ((LF.map ((2 : ℚ) • 𝟙 V)).hom x) := rfl
  have hright : (e.hom.app V ≫ F.map ((2 : ℚ) • 𝟙 V)).hom x =
      ULift.up (6 : ℚ) := by
    change (F.map ((2 : ℚ) • 𝟙 V)).hom ((e.hom.app V).hom x) = ULift.up (6 : ℚ)
    rw [class_value, F.map_smul, F.map_id]
    change ULift.up ((2 : ℚ) * 3) = ULift.up (6 : ℚ)
    exact congrArg (ULift.up : ℚ → ULift.{1, 0} ℚ) (by norm_num)
  exact hleft.symm.trans (he.trans hright)

private abbrev alpha : F ⟶ F := (2 : ℚ) • 𝟙 F

private lemma derived_alpha : NatTrans.leftDerived alpha 0 = (2 : ℚ) • 𝟙 LF := by
  rw [alpha, NatTrans.leftDerived_smul, NatTrans.leftDerived_id]

example : (e.hom.app V).hom (((NatTrans.leftDerived alpha 0).app V).hom x) =
    ULift.up (6 : ℚ) := by
  rw [derived_alpha]
  rw [NatTrans.app_smul, NatTrans.id_app]
  change (e.hom.app V).hom ((2 : ℚ) • x) = ULift.up (6 : ℚ)
  rw [(e.hom.app V).hom.map_smul, class_value]
  change ULift.up ((2 : ℚ) * 3) = ULift.up (6 : ℚ)
  exact congrArg (ULift.up : ℚ → ULift.{1, 0} ℚ) (by norm_num)

example : NatTrans.leftDerivedHomLinearMap ℚ (F := F) (G := F) 0 alpha =
    (2 : ℚ) • 𝟙 LF := derived_alpha

end MathlibExtTest.LeftDerivedScalarLinearity
