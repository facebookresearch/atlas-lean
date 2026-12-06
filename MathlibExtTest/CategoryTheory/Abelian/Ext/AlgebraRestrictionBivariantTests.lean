/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExtTest.CategoryTheory.Abelian.Ext.MatrixCoefficientObstructionModel
import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelBivariantSquare
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Bivariant quotients under a nonidentity algebra restriction

The native matrix-ring homomorphism from `Z/4` to `Z/2` has a concrete
nonzero element in its kernel. Its exact restriction-of-scalars functor
gives an actual square with the two constant additive-diagram functors.
The coefficient components agree because the restricted scalar action is
the action through that ring homomorphism.

The lower-projection mixed class is constructed over both module categories
before comparison. Its nonzero reader is proved on each actual source image;
restriction is not assumed to preserve the quotient class or an injective
model. The comparison then computes that class and satisfies the two-sided
coefficient interchange with the actual swap maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.Abelian.Ext.FunctorImageCokernel
open ExtCoefficientMatrixModel

namespace AlgebraRestrictionBivariantTests

private abbrev A : C₂ ⥤ C₄ := ModuleCat.restrictScalars reductionRing
private abbrev X₂ : C₂ := ModuleCat.of R₂ R₂
private abbrev Xᵣ : C₄ := A.obj X₂
private abbrev α₂ := coefficient₂ (reductionRing r)
private abbrev β₂ := coefficient₂ (reductionRing b)
private abbrev s₂ := coefficient₂ (reductionRing s)

private def restrictionIso : F₂ ⋙ (𝟭 D) ≅ A ⋙ F₄ :=
  NatIso.ofComponents (fun M => Iso.refl _) (fun f => by rfl)

private theorem coefficient_square (a : R₄) :
    restrictionIso.hom ≫ whiskerLeft A (coefficient₄ a) =
      whiskerRight (coefficient₂ (reductionRing a)) (𝟭 D) ≫ restrictionIso.hom := by
  apply NatTrans.ext
  intro M
  apply NatTrans.ext
  intro i
  apply AddCommGrpCat.ext
  intro x
  rfl

private theorem reduction_kernel : reductionRing ((2 : ℤ) • (1 : R₄)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reductionRing, Matrix.one_apply]

private theorem reduction_kernel_nonzero : ((2 : ℤ) • (1 : R₄)) ≠ 0 := by
  intro h
  have hc := congrArg (fun a : R₄ => a 0 0) h
  norm_num at hc

private theorem reduction_b_nonzero : reductionRing b ≠ 0 := by
  intro h
  have hc := congrArg (fun a : R₂ => a 1 1) h
  norm_num [reductionRing, b, r, s, Matrix.mul_apply, Fin.sum_univ_two] at hc

private theorem reduction_r_b : reductionRing r * reductionRing b = 0 := by
  rw [← reductionRing.map_mul, r_b_zero, reductionRing.map_zero]

private theorem reduction_b_square : reductionRing b * reductionRing b = reductionRing b := by
  rw [← reductionRing.map_mul, b_square]

private def sourceEval : Ext.{1} (F₂.obj X₂) (F₂.obj X₂) 0 →+ R₂ :=
  (AddMonoidHom.mk' (fun f : F₂.obj X₂ ⟶ F₂.obj X₂ =>
      (f.app point).hom (reductionRing b)) (by intros; rfl)).comp
    Ext.addEquiv₀.toAddMonoidHom

private theorem sourceEval_zero (z : Ext.{0} X₂ X₂ 0) :
    sourceEval ((z.mapExactFunctor F₂).comp (Ext.mk₀ (α₂.app X₂)) (add_zero 0)) = 0 := by
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective X₂ X₂).surjective z
  rw [← hf, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, native_mk_read]
  have hl := f.hom.map_smul (reductionRing b) (1 : R₂)
  change f.hom (reductionRing b * 1) = reductionRing b * f.hom 1 at hl
  rw [mul_one] at hl
  change reductionRing r * f.hom (reductionRing b) = 0
  rw [hl, ← mul_assoc, reduction_r_b, zero_mul]

private def sourceReader : MixedCokernel α₂ X₂ X₂ 0 →+ R₂ :=
  mixedDesc α₂ X₂ X₂ 0 sourceEval sourceEval_zero

private abbrev sourceClass : MixedCokernel α₂ X₂ X₂ 0 := Ext.mk₀ (β₂.app X₂)

private theorem sourceClass_value : sourceReader sourceClass = reductionRing b := by
  rw [sourceReader, mixedDesc_mk, native_mk_read]
  change reductionRing b * reductionRing b = reductionRing b
  exact reduction_b_square

private theorem sourceClass_nonzero : sourceClass ≠ 0 := by
  intro h
  have hv := sourceClass_value
  rw [h, sourceReader.map_zero] at hv
  exact reduction_b_nonzero hv.symm

private def targetEval : Ext.{1} (F₄.obj Xᵣ) (F₄.obj Xᵣ) 0 →+ R₂ :=
  (AddMonoidHom.mk' (fun f : F₄.obj Xᵣ ⟶ F₄.obj Xᵣ =>
      (f.app point).hom (reductionRing b)) (by intros; rfl)).comp
    Ext.addEquiv₀.toAddMonoidHom

private theorem targetEval_zero (z : Ext.{0} Xᵣ Xᵣ 0) :
    targetEval ((z.mapExactFunctor F₄).comp (Ext.mk₀ (α.app Xᵣ)) (add_zero 0)) = 0 := by
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective Xᵣ Xᵣ).surjective z
  rw [← hf, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, native_mk_read]
  have hl := f.hom.map_smul b (1 : R₂)
  change f.hom (reductionRing b * 1) = reductionRing b * f.hom 1 at hl
  rw [mul_one] at hl
  change reductionRing r * f.hom (reductionRing b) = 0
  rw [hl, ← mul_assoc, reduction_r_b, zero_mul]

private def targetReader : MixedCokernel α Xᵣ Xᵣ 0 →+ R₂ :=
  mixedDesc α Xᵣ Xᵣ 0 targetEval targetEval_zero

private abbrev targetClass : MixedCokernel α Xᵣ Xᵣ 0 := Ext.mk₀ (β.app Xᵣ)

private theorem targetClass_value : targetReader targetClass = reductionRing b := by
  rw [targetReader, mixedDesc_mk, native_mk_read]
  change reductionRing b * reductionRing b = reductionRing b
  exact reduction_b_square

private theorem targetClass_nonzero : targetClass ≠ 0 := by
  intro h
  have hv := targetClass_value
  rw [h, targetReader.map_zero] at hv
  exact reduction_b_nonzero hv.symm

private def restrictionComparison : MixedCokernel α₂ X₂ X₂ 0 →+
    MixedCokernel α Xᵣ Xᵣ 0 :=
  mapMixedSquare A (𝟭 D) restrictionIso restrictionIso α₂ α
    (coefficient_square r) X₂ X₂ 0

private theorem restrictionComparison_class : restrictionComparison sourceClass = targetClass := by
  rw [restrictionComparison, mapMixedSquare_mk, Ext.id_mapExactFunctor]
  change (((Ext.mk₀ (𝟙 (F₄.obj Xᵣ))).comp
    (Ext.mk₀ (β.app Xᵣ)) (zero_add 0)).comp
      (Ext.mk₀ (𝟙 (F₄.obj Xᵣ))) (add_zero 0) : MixedCokernel α Xᵣ Xᵣ 0) =
    (Ext.mk₀ (β.app Xᵣ) : MixedCokernel α Xᵣ Xᵣ 0)
  rw [Ext.mk₀_id_comp, Ext.comp_mk₀_id]

private theorem restriction_bivariant_interchange :
    mapMixedSquare A (𝟭 D) restrictionIso restrictionIso
        (bivariantCoefficient α₂ s₂ s₂) (bivariantCoefficient α σ τ)
        (bivariantCoefficient_square A (𝟭 D)
          restrictionIso restrictionIso restrictionIso restrictionIso
          s₂ α₂ s₂ σ α τ (coefficient_square s) (coefficient_square r)
            (coefficient_square s)) X₂ X₂ 0
      (bivariantMap α₂ s₂ s₂ X₂ X₂ 0 sourceClass) =
    bivariantMap α σ τ Xᵣ Xᵣ 0 (restrictionComparison sourceClass) := by
  exact DFunLike.congr_fun
    (mapMixedSquare_bivariant A (𝟭 D)
      restrictionIso restrictionIso restrictionIso restrictionIso
      s₂ α₂ s₂ σ α τ (coefficient_square s) (coefficient_square r)
        (coefficient_square s) X₂ X₂ 0) sourceClass

private theorem reduced_bad_square :
    coefficient₂ (reductionRing r) ≫ coefficient₂ (reductionRing s) ≠
      coefficient₂ (reductionRing s) ≫ coefficient₂ (reductionRing r) := by
  intro h
  have hc := congrArg (fun η => ((η.app X₂).app point).hom (1 : R₂)) h
  change reductionRing s * (reductionRing r * 1) =
    reductionRing r * (reductionRing s * 1) at hc
  have h01 := congrArg (fun a : R₂ => a 0 1) hc
  norm_num [reductionRing, r, s, Matrix.mul_apply, Fin.sum_univ_two] at h01

example : reductionRing ((2 : ℤ) • (1 : R₄)) = 0 ∧
    ((2 : ℤ) • (1 : R₄)) ≠ 0 ∧ sourceClass ≠ 0 ∧ targetClass ≠ 0 ∧
    sourceReader sourceClass = reductionRing b ∧ targetReader targetClass = reductionRing b ∧
    restrictionComparison sourceClass = targetClass ∧ restrictionComparison sourceClass ≠ 0 ∧
    (coefficient₂ (reductionRing r) ≫ coefficient₂ (reductionRing s) ≠
      coefficient₂ (reductionRing s) ≫ coefficient₂ (reductionRing r)) :=
  ⟨reduction_kernel, reduction_kernel_nonzero, sourceClass_nonzero, targetClass_nonzero,
    sourceClass_value, targetClass_value, restrictionComparison_class,
    by rw [restrictionComparison_class]; exact targetClass_nonzero, reduced_bad_square⟩

end AlgebraRestrictionBivariantTests
