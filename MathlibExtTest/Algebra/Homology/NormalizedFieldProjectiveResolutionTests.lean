/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedProjectiveResolution
public import MathlibExt.CategoryTheory.Comonad.BarResolutionAsphericity
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# A normalized projective resolution over the three-element field

The native free/forget adjunction on ZMod 3 gives its actual augmented comonadic bar. A linear
counit section sends a scalar a to a times the independently formed free generator [1]. The
public bar construction supplies a right extra degeneracy from that section, and every raw
term is projective by its native field-module basis.

The general factory is applied with the identity conservative functor. Its normalized
degree-zero unit is nonzero and its augmentation has value 1. The actual bar map induced by
multiplication by 2 gives augmentation value 2 on that unit.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

namespace NormalizedFieldProjectiveResolutionTests

private abbrev k := ZMod 3
private abbrev C := ModuleCat.{0} k
private abbrev M : C := ModuleCat.of k k
private abbrev adj := ModuleCat.adj k
private abbrev G := adj.toComonad
private abbrev P := Comonad.resolutionAugmented G M

private def rawUnit : G.obj M := ModuleCat.freeMk (R := k) (1 : M)

private lemma counit_free : G.ε.app M = ModuleCat.freeDesc (𝟙 (M : Type)) := by
  change adj.counit.app M = ModuleCat.freeDesc (𝟙 (M : Type))
  rw [← adj.homEquiv_symm_id M, ModuleCat.adj_homEquiv]
  rfl

private lemma counit_unit : (G.ε.app M).hom rawUnit = (1 : M) := by
  rw [counit_free]
  exact ModuleCat.freeDesc_apply (𝟙 (M : Type)) (1 : M)

private def counitSection : M ⟶ G.obj M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k (G.obj M) rawUnit)

private lemma section_counit : counitSection ≫ G.ε.app M = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (G.ε.app M).hom (a • rawUnit) = a
  rw [map_smul, counit_unit]
  change a * 1 = a
  exact mul_one a

private def rawED : SimplicialObject.Augmented.RightExtraDegeneracy P :=
  Comonad.resolutionRightExtraOfCounitSection G M counitSection section_counit

private def mappedED : SimplicialObject.Augmented.RightExtraDegeneracy
    (NormalizedAugmentation.mapped (𝟭 C) P) :=
  rawED.map (𝟭 C)

private theorem raw_projective (n : ℕ) :
    Projective (P.left.obj (op (SimplexCategory.mk n))) :=
  ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k _)

private def resolution : ProjectiveResolution P.right :=
  SimplicialObject.Augmented.normalizedProjectiveResolution
    (𝟭 C) P raw_projective mappedED

private abbrev N := NormalizedAugmentation.complex P
private abbrev A := (alternatingFaceMapComplex C).obj P.left

private def barUnit : A.X 0 :=
  (Comonad.resolutionBarObjIso G M 0).inv.hom rawUnit

private def normalizedUnit : resolution.complex.X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex P.left).f 0).hom barUnit

private def pointIso : P.right ≅ M :=
  eqToIso (Comonad.resolutionAugmented_point G M)

private def augmentationDetector : resolution.complex.X 0 ⟶ M :=
  resolution.π.f 0 ≫ pointIso.hom

private lemma inclusion_unit : ((inclusionOfMooreComplexMap P.left).f 0).hom
    normalizedUnit = barUnit := by
  have h := congrArg (fun f : A ⟶ A => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap P.left)
  have h' : (DoldKan.PInftyToNormalizedMooreComplex P.left).f 0 ≫
      (inclusionOfMooreComplexMap P.left).f 0 = 𝟙 (A.X 0) := by
    simpa only [HomologicalComplex.comp_f, DoldKan.PInfty_f_0] using! h
  exact ConcreteCategory.congr_hom h' barUnit

private lemma augmentation_unit : augmentationDetector.hom normalizedUnit = (1 : M) := by
  dsimp only [augmentationDetector, resolution,
    SimplicialObject.Augmented.normalizedProjectiveResolution,
    NormalizedAugmentation.augmentation]
  rw [HomologicalComplex.comp_f, AlternatingFaceMapComplex.ε_app_f_zero]
  change pointIso.hom.hom
    ((P.hom.app (op (SimplexCategory.mk 0))).hom
      (((inclusionOfMooreComplexMap P.left).f 0).hom normalizedUnit)) = (1 : M)
  rw [inclusion_unit, Comonad.resolutionAugmented_hom_zero]
  have hb : (Comonad.resolutionBarObjIso G M 0).inv.hom rawUnit = rawUnit := by
    change ModuleCat.Hom.hom (𝟙 (G.obj M)) rawUnit = rawUnit
    rfl
  have hp : pointIso.hom = (𝟙 M : M ⟶ M) := by
    unfold pointIso
    change (eqToIso (show M = M from Comonad.resolutionAugmented_point G M)).hom = 𝟙 M
    rfl
  dsimp only [barUnit]
  rw [hp, hb]
  change (G.ε.app M).hom rawUnit = (1 : M)
  exact counit_unit

private def twice : M ⟶ M := ModuleCat.ofHom ((2 : k) • LinearMap.id)
private def barTwice := Comonad.resolutionHom G twice
private def normalizedTwice : resolution.complex ⟶ resolution.complex :=
  (normalizedMooreComplex C).map barTwice.left

private lemma twice_unit : augmentationDetector.hom
    ((normalizedTwice.f 0).hom normalizedUnit) = (2 : M) := by
  have h := NormalizedAugmentation.augmentation_naturality barTwice
  have h0 := congrArg (fun f : N ⟶ (ChainComplex.single₀ C).obj P.right => f.f 0) h
  have h0' : normalizedTwice.f 0 ≫ resolution.π.f 0 =
      resolution.π.f 0 ≫ barTwice.right := by
    simpa only [normalizedTwice, resolution,
      SimplicialObject.Augmented.normalizedProjectiveResolution,
      HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using! h0
  have hv := ConcreteCategory.congr_hom h0' normalizedUnit
  have hpoint := congrArg pointIso.hom.hom hv
  have hv' : augmentationDetector.hom ((normalizedTwice.f 0).hom normalizedUnit) =
      twice.hom (augmentationDetector.hom normalizedUnit) := by
    simpa only [augmentationDetector, normalizedTwice, pointIso, barTwice,
      Comonad.resolutionHom_right] using! hpoint
  rw [augmentation_unit] at hv'
  exact hv'.trans (by change (2 : k) * 1 = 2; exact mul_one _)

/-- The independently formed free unit has its actual nonzero counit value. -/
example : (G.ε.app M).hom rawUnit = (1 : M) ∧ rawUnit ≠ 0 := by
  refine ⟨counit_unit, ?_⟩
  intro h
  have hh := counit_unit
  rw [h, map_zero] at hh
  exact (by decide : (0 : k) ≠ 1) hh

/-- The computed section is a genuine counit section. -/
example : counitSection ≫ G.ε.app M = 𝟙 M := section_counit

/-- Every raw term is projective by the field basis, without a target-projectivity input. -/
example (n : ℕ) : Projective (P.left.obj (op (SimplexCategory.mk n))) := raw_projective n

/-- The derived extra degeneracy carries the actual bar augmentation section. -/
example : rawED.s' ≫ P.hom.app (op (SimplexCategory.mk 0)) = 𝟙 P.right :=
  rawED.s'_comp_ε

/-- The actual normalized augmentation retains the independently formed unit value. -/
example : augmentationDetector.hom normalizedUnit = (1 : M) := augmentation_unit

/-- The normalized unit is nonzero, detected by the actual augmentation. -/
example : normalizedUnit ≠ 0 := by
  intro h
  have hh := augmentation_unit
  rw [h, map_zero] at hh
  exact (by decide : (0 : k) ≠ 1) hh

/-- The nonidentity coefficient map gives nonzero value two through the normalized bar map. -/
example : augmentationDetector.hom ((normalizedTwice.f 0).hom normalizedUnit) = (2 : M) ∧
    (normalizedTwice.f 0).hom normalizedUnit ≠ 0 := by
  refine ⟨twice_unit, ?_⟩
  intro h
  have hh := twice_unit
  rw [h, map_zero] at hh
  exact (by decide : (0 : k) ≠ 2) hh

end NormalizedFieldProjectiveResolutionTests

end
