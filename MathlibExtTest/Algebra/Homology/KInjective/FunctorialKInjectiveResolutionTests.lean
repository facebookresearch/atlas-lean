/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Toskua
-/
module

import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
import MathlibExtTest.Algebra.Homology.KInjective.UnboundedIntegerComplex
meta import Mathlib.Tactic.NormNum

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.KInjectiveTests

def resolvedComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).obj originalComplex

def resolutionInclusion : originalComplex ⟶ resolvedComplex :=
  (kInjectiveResolutionInclusion (ModuleCat.{0} ℤ)).app originalComplex

example : resolvedComplex.IsKInjective := by
  dsimp only [resolvedComplex]
  infer_instance

example : QuasiIso resolutionInclusion :=
  (functorialKInjectiveResolution (ModuleCat.{0} ℤ)).quasiIso originalComplex

example (n : ℤ) : Injective (resolvedComplex.X n) := by
  dsimp only [resolvedComplex]
  infer_instance

example :
    ((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4
        (resolutionInclusion.f 4 rawPoint) = resolutionInclusion.f 4 (2, 6) := by
  have h := congrArg (fun f : originalComplex ⟶ resolvedComplex => f.f 4)
    ((kInjectiveResolutionInclusion (ModuleCat.{0} ℤ)).naturality diagonalMap)
  change diagonalMap.f 4 ≫ resolutionInclusion.f 4 = resolutionInclusion.f 4 ≫
    ((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4 at h
  have hlinear := congrArg
    (fun k : originalComplex.X 4 ⟶ resolvedComplex.X 4 => k.hom) h
  simp only [ModuleCat.hom_comp] at hlinear
  have hp := LinearMap.congr_fun hlinear rawPoint
  change (((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4).hom
    ((resolutionInclusion.f 4).hom rawPoint) = (resolutionInclusion.f 4).hom (2, 6)
  change (resolutionInclusion.f 4).hom ((diagonalMap.f 4).hom rawPoint) =
    (((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4).hom
      ((resolutionInclusion.f 4).hom rawPoint) at hp
  have hraw : (diagonalMap.f 4).hom rawPoint = (2, 6) := rfl
  rw [hraw] at hp
  exact hp.symm

example : resolutionInclusion.f 2 rawPoint ≠ resolutionInclusion.f 2 (2, 6) := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective (resolutionInclusion.f 2)).1
    (kInjectiveResolutionInclusion_f_mono (ModuleCat.{0} ℤ) originalComplex 2)
  have hp : rawPoint = (2, 6) := hinj h
  have hfirst : (1 : ℤ) = 2 := congrArg Prod.fst hp
  norm_num at hfirst

/-- The integral singleton supplies actual nonzero values before taking a resolution. -/
def cellSource : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- The identity cone is a nonzero acyclic disk, not a zero-complex test. -/
def cellDisk : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.mappingCone (𝟙 cellSource)

private theorem cellDisk_acyclic : cellDisk.Acyclic :=
  HomologicalComplex.acyclic_of_homotopy_id_zero
    (CochainComplex.mappingCone.homotopyToZeroOfId cellSource)

private theorem cellSource_zero_not_isZero : ¬ IsZero (cellSource.X 0) := by
  intro hz
  have hZ : IsZero (ModuleCat.of ℤ ℤ) :=
    hz.of_iso (HomologicalComplex.singleObjXSelf
      (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have hid : (𝟙 (ModuleCat.of ℤ ℤ)) = 0 := hZ.eq_of_src _ _
  have hvalue := ConcreteCategory.congr_hom hid (1 : ℤ)
  norm_num at hvalue

private theorem cellDisk_not_isZero : ¬ IsZero cellDisk := by
  intro hz
  have hzero : IsZero (cellDisk.X 0) :=
    (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_isZero hz
  have hin : (CochainComplex.mappingCone.inr (𝟙 cellSource)).f 0 = 0 :=
    hzero.eq_of_tgt _ _
  have hid : 𝟙 (cellSource.X 0) = 0 := by
    rw [← CochainComplex.mappingCone.inr_f_snd_v (𝟙 cellSource) 0, hin, zero_comp]
  exact cellSource_zero_not_isZero ((IsZero.iff_id_eq_zero _).2 hid)

/-- The coefficient map doubles the actual integral disk. On the singleton summand it
sends the raw integer `1` to `2` before the cell attachment or resolution comparison. -/
def diskDouble : cellDisk ⟶ cellDisk := (𝟙 cellDisk) + (𝟙 cellDisk)

private theorem diskDouble_not_zero : diskDouble ≠ 0 := by
  intro h
  have hdegree := congrArg (fun f : cellDisk ⟶ cellDisk => f.f 0) h
  let e : cellSource.X 0 ≅ ModuleCat.of ℤ ℤ := by
    change ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).X 0 ≅ ModuleCat.of ℤ ℤ
    exact HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)
  have hraw := congrArg (fun f => e.inv ≫
    (CochainComplex.mappingCone.inr (𝟙 cellSource)).f 0 ≫ f ≫
    (CochainComplex.mappingCone.snd (𝟙 cellSource)).v 0 0 (add_zero 0) ≫ e.hom) hdegree
  let inclusion : cellSource.X 0 ⟶ cellDisk.X 0 :=
    (CochainComplex.mappingCone.inr (𝟙 cellSource)).f 0
  let projection : cellDisk.X 0 ⟶ cellSource.X 0 :=
    (CochainComplex.mappingCone.snd (𝟙 cellSource)).v 0 0 (add_zero 0)
  have hsplit : inclusion ≫ projection = 𝟙 (cellSource.X 0) :=
    CochainComplex.mappingCone.inr_f_snd_v (𝟙 cellSource) 0
  have htwo : (𝟙 (ModuleCat.of ℤ ℤ)) + (𝟙 (ModuleCat.of ℤ ℤ)) = 0 := by
    have hid : e.inv ≫ inclusion ≫ projection ≫ e.hom = 𝟙 (ModuleCat.of ℤ ℤ) := by
      calc
        _ = e.inv ≫ (inclusion ≫ projection) ≫ e.hom := by
          simp only [Category.assoc]
        _ = e.inv ≫ 𝟙 (cellSource.X 0) ≫ e.hom :=
          congrArg (fun q => e.inv ≫ q ≫ e.hom) hsplit
        _ = e.inv ≫ e.hom := by simp only [Category.id_comp]
        _ = _ := e.inv_hom_id
    have hsum : e.inv ≫ inclusion ≫ (diskDouble.f 0) ≫ projection ≫ e.hom =
        𝟙 (ModuleCat.of ℤ ℤ) + 𝟙 (ModuleCat.of ℤ ℤ) := by
      dsimp only [diskDouble]
      rw [HomologicalComplex.add_f_apply, HomologicalComplex.id_f]
      calc
        _ = (e.inv ≫ inclusion ≫ projection ≫ e.hom) +
            (e.inv ≫ inclusion ≫ projection ≫ e.hom) := by
          simp only [Preadditive.comp_add, Preadditive.add_comp,
            Category.id_comp, Category.comp_id]
        _ = _ := congrArg (fun q => q + q) hid
    have hraw' : e.inv ≫ inclusion ≫ (diskDouble.f 0) ≫ projection ≫ e.hom =
        e.inv ≫ inclusion ≫ (0 : cellDisk.X 0 ⟶ cellDisk.X 0) ≫ projection ≫ e.hom := by
      exact hraw
    calc
      𝟙 (ModuleCat.of ℤ ℤ) + 𝟙 (ModuleCat.of ℤ ℤ) = _ := hsum.symm
      _ = _ := hraw'
      _ = 0 := by simp only [Limits.comp_zero, Limits.zero_comp]
  have hvalue := ConcreteCategory.congr_hom htwo (1 : ℤ)
  norm_num at hvalue

/-- The singleton family of actual disks gives the native cone-attachment step. -/
def diskCellAttachment : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (CochainComplex.killMapsObjectFunctor (ModuleCat.{0} ℤ) Unit
    (fun _ => cellDisk)).obj cellDisk

def diskCellInclusion : cellDisk ⟶ diskCellAttachment :=
  (CochainComplex.killMapsObjectInclusion (ModuleCat.{0} ℤ) Unit
    (fun _ => cellDisk)).app cellDisk

example : ¬ IsZero cellDisk ∧ diskDouble ≠ 0 :=
  ⟨cellDisk_not_isZero, diskDouble_not_zero⟩

example : QuasiIso diskCellInclusion :=
  CochainComplex.killMapsObjectInclusion_quasiIso (ModuleCat.{0} ℤ) Unit
    (fun _ => cellDisk) (fun _ => cellDisk_acyclic) cellDisk

example : homotopic (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
    (diskDouble ≫ diskCellInclusion) 0 :=
  CochainComplex.killMapsObjectInclusion_kills_map (ModuleCat.{0} ℤ) Unit
    (fun _ => cellDisk) cellDisk () diskDouble

example : MorphismProperty.IsStableUnderFilteredColimits.{0, 0}
    (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) := by
  infer_instance

end CochainComplex.KInjectiveTests
