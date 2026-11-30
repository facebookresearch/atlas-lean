/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.MonoidalPreservesColimits
import MathlibExt.Algebra.Homology.QuasiIsoColimits
import MathlibExt.Algebra.Homology.ProjectiveResolutionAugment
import MathlibExt.Algebra.Homology.ProjectiveResolutionNormalization
import MathlibExt.Algebra.Category.ModuleCat.ExactFilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Filtered module tensor inference and actual augmented resolution values

The shape is the nonterminal filtered preorder ℕ and the module category is ModuleCat.{0} ℤ.
Exactness of its colimits is earned from the existing additive-group supplier. Tensor-colimit
and colimit-homology instances are inferred on this concrete category. The regular integer
resolution has the actual augmentation 3↦3; its augmented complex is acyclic. The zero-object
normalization branch is tested separately.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace MathlibExtTest.FilteredTensorAugmentation

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ ℤ

private instance integer_projective : Projective A :=
  ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ ℤ)

private instance exact_nat_colimits : HasExactColimitsOfShape ℕ C :=
  ModuleCat.hasExactFilteredColimitsOfShape ℤ ℕ

private instance nat_colimit_additive : (colim (J := ℕ) (C := C)).Additive :=
  preservesFiniteColimits_le_additiveFunctor (ℕ ⥤ C) C _ (by infer_instance)

private abbrev integerResolution := ProjectiveResolution.self A

example : IsFiltered ℕ := inferInstance

example : PreservesColimitsOfShape ℕ (tensorLeft integerResolution.complex) := inferInstance

example : PreservesColimitsOfShape ℕ (tensorRight integerResolution.complex) := inferInstance

example : (colim (J := ℕ) (C := C)).PreservesHomology := inferInstance

private abbrev constantDiagram : ℕ ⥤ ChainComplex C ℕ :=
  (Functor.const ℕ).obj integerResolution.complex

private def negativeStages : constantDiagram ⟶ constantDiagram := -𝟙 constantDiagram

private def stageNegation : integerResolution.complex ≅ integerResolution.complex where
  hom := -𝟙 integerResolution.complex
  inv := -𝟙 integerResolution.complex
  hom_inv_id := by simp
  inv_hom_id := by simp

example : QuasiIso (colim.map negativeStages) := by
  apply HomologicalComplex.quasiIso_of_isColimit_of_objectwise negativeStages
    (colimit.cocone constantDiagram) (colimit.cocone constantDiagram)
    (colimit.isColimit constantDiagram) (colimit.isColimit constantDiagram)
    (colim.map negativeStages)
  · intro n
    exact colimit.ι_map negativeStages n
  · intro n
    dsimp only [negativeStages]
    change QuasiIso stageNegation.hom
    infer_instance

example : (integerResolution.augmented.d 1 0).hom (3 : ℤ) = 3 := by
  rw [ProjectiveResolution.augmented_d_one_zero]
  change (𝟙 A).hom (3 : ℤ) = 3
  rfl

example : integerResolution.augmented.Acyclic := integerResolution.augmented_acyclic

private def actualAugmentation : integerResolution.complex ⟶ (ChainComplex.single₀ C).obj A :=
  (ChainComplex.toSingle₀Equiv integerResolution.complex A).symm
    ⟨integerResolution.π.f 0, integerResolution.complex_d_comp_π_f_zero⟩

example : QuasiIso actualAugmentation := by
  dsimp only [actualAugmentation]
  apply ChainComplex.quasiIso_toSingle₀_of_augment_acyclic
  exact integerResolution.augmented_acyclic

example : (actualAugmentation.f 0).hom (3 : ℤ) = 3 := by
  dsimp only [actualAugmentation]
  rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  change (𝟙 A).hom (3 : ℤ) = 3
  rfl

private def zeroResolution : ProjectiveResolution (0 : C) :=
  ProjectiveResolution.ofIsZero (0 : C) (isZero_zero C)

example : zeroResolution.zeroNormalized = ProjectiveResolution.ofIsZero (0 : C)
    (isZero_zero C) := zeroResolution.zeroNormalized_of_isZero (isZero_zero C)

example : IsZero (zeroResolution.zeroNormalized.complex.X 0) :=
  zeroResolution.zeroNormalized_complex_X_isZero (isZero_zero C) 0

example : (zeroResolution.zeroNormalized.π.f 0).hom 0 = 0 :=
  (zeroResolution.zeroNormalized.π.f 0).hom.map_zero

end MathlibExtTest.FilteredTensorAugmentation
