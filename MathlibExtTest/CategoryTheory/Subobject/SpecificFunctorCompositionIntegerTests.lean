/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.SpecificFunctorCompositionCoherence
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Evaluation followed by forgetting scalars on a nonconstant boundary map

The same two-object integer diagram has multiplication by2 at one vertex
and by4 at the other. Actual evaluation and forgetting scalars are composed.
The independently constructed mod2/mod4 readers distinguish the order-two
and order-four cokernel classes. The direct and iterated canonical charts
are evaluated on these raw projection classes.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.SpecificFunctorComposition

private abbrev M := ModuleCat.{0} ℤ
private abbrev A := AddCommGrpCat.{0}
private abbrev J := Discrete (Fin 2)
private abbrev Z : M := ModuleCat.of ℤ ℤ
private def mult (k : ℤ) : Z ⟶ Z := ModuleCat.ofHom (k • LinearMap.id)
private def diagram : J ⥤ M := Discrete.functor (fun _ => Z)
private def boundary : diagram ⟶ diagram :=
  Discrete.natTrans (fun i => mult (if i.as = 0 then 2 else 4))
private abbrev eval (i : Fin 2) : (J ⥤ M) ⥤ M := (evaluation J M).obj (Discrete.mk i)
private abbrev forgetScalars : M ⥤ A := forget₂ M A

private def modN (n : ℕ) : Z ⟶ ModuleCat.of ℤ (ZMod n) := ModuleCat.ofHom
  { toFun := fun x => (x : ZMod n), map_add' := Int.cast_add
    map_smul' := fun a x => by
      simpa only [RingHom.id_apply, Int.coe_castAddHom] using (Int.castAddHom (ZMod n)).map_zsmul a x }

private def reader2 : cokernel ((eval 0 ⋙ forgetScalars).map boundary) ⟶
    AddCommGrpCat.of (ZMod 2) :=
  cokernel.desc _ (forgetScalars.map (modN 2)) (by
    have hz : (eval 0).map boundary ≫ modN 2 = 0 := by
      apply ModuleCat.hom_ext
      ext x
      change ((2 * x : ℤ) : ZMod 2) = 0
      simp
    rw [← forgetScalars.map_comp, hz, forgetScalars.map_zero])

private def reader4 : cokernel ((eval 1 ⋙ forgetScalars).map boundary) ⟶
    AddCommGrpCat.of (ZMod 4) :=
  cokernel.desc _ (forgetScalars.map (modN 4)) (by
    have hz : (eval 1).map boundary ≫ modN 4 = 0 := by
      apply ModuleCat.hom_ext
      ext x
      change ((4 * x : ℤ) : ZMod 4) = 0
      simp
    rw [← forgetScalars.map_comp, hz, forgetScalars.map_zero])

private def raw (i : Fin 2) := (eval i ⋙ forgetScalars).map (cokernel.π boundary)
private def direct (i : Fin 2) := (PreservesCokernel.iso (eval i ⋙ forgetScalars) boundary).hom
private def iterated (i : Fin 2) :=
  forgetScalars.map (PreservesCokernel.iso (eval i) boundary).hom ≫
    (PreservesCokernel.iso forgetScalars ((eval i).map boundary)).hom

private lemma direct_eq_iterated (i : Fin 2) : direct i = iterated i :=
  Functor.preservedCokernelIso_comp_hom (eval i) forgetScalars boundary

private lemma read2_projection : raw 0 ≫ direct 0 ≫ reader2 = forgetScalars.map (modN 2) := by
  rw [raw, direct, ← Category.assoc, PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _
private lemma read4_projection : raw 1 ≫ direct 1 ≫ reader4 = forgetScalars.map (modN 4) := by
  rw [raw, direct, ← Category.assoc, PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

example : reader2.hom ((iterated 0).hom ((raw 0).hom 1)) = (1 : ZMod 2) := by
  have hv := congrArg (fun f => f.hom 1) read2_projection
  rw [direct_eq_iterated] at hv
  simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
    forgetScalars, modN] using hv

example : reader2.hom ((direct 0).hom ((raw 0).hom 3)) = (1 : ZMod 2) := by
  have hv := congrArg (fun f => f.hom 3) read2_projection
  simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
    forgetScalars, modN] using hv

example : reader4.hom ((iterated 1).hom ((raw 1).hom 2)) = (2 : ZMod 4) ∧
    reader4.hom ((direct 1).hom ((raw 1).hom 4)) = (0 : ZMod 4) := by
  have h2 := congrArg (fun f => f.hom 2) read4_projection
  have h4 := congrArg (fun f => f.hom 4) read4_projection
  rw [direct_eq_iterated] at h2
  constructor
  · simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
      forgetScalars, modN] using h2
  · simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
      forgetScalars, modN] using h4

end MathlibExtTest.SpecificFunctorComposition
