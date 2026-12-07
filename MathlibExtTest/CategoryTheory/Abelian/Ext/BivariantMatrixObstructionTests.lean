/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExtTest.CategoryTheory.Abelian.Ext.MatrixCoefficientObstructionModel
import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelBivariantActions
import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelRectangleArrow
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Ulift
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Nonzero bivariant matrix and obstruction comparisons

Two swap coefficient maps carry the lower-projection mixed class to the
upper-projection mixed class. Both classes are nonzero. The induced rectangle
maps have nonzero kernel, image and cokernel readouts. Matrix entries verify
the coefficient square and distinguish the incorrect corner.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.Abelian.Ext.FunctorImageCokernel
open ExtCoefficientMatrixModel

namespace BivariantMatrixObstructionTests

private abbrev P : C₄ᵒᵖ × C₄ := (Opposite.op X, X)

private theorem transport_mk {η η' : F₄ ⟶ F₄} (h : η = η')
    (z : Ext.{1} (F₄.obj X) (F₄.obj X) 0) :
    ((eqToHom (congrArg (fun a => mixedFamily a 0) h)).app P).hom
      (z : MixedCokernel η X X 0) = (z : MixedCokernel η' X X 0) := by
  cases h
  rfl

private theorem swap_bivariant_coefficient : bivariantCoefficient α σ τ = β := by
  rw [bivariantCoefficient, coefficient₄_comp, coefficient₄_comp, ← mul_assoc]
  rfl

private def swapImage : MixedCokernel β X X 0 :=
  ((eqToHom (congrArg (fun a => mixedFamily a 0) swap_bivariant_coefficient)).app P).hom
    (bivariantMap α σ τ X X 0 mixedB)

private theorem swapImage_eq : swapImage = mixedR := by
  rw [swapImage, bivariantMap_mk, transport_mk, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  have hc : (σ.app X ≫ β.app X) ≫ τ.app X = α.app X := by
    have h := congrArg (fun η => η.app X)
      ((congrArg (fun η => η ≫ τ) (coefficient₄_comp s b)).trans
        (coefficient₄_comp (b * s) s))
    simpa only [NatTrans.comp_app, ← mul_assoc, s_b_s] using h
  exact congrArg (fun f => (Ext.mk₀ f : MixedCokernel β X X 0)) hc

private theorem swapImage_nonzero : swapImage ≠ 0 := by
  rw [swapImage_eq]
  exact mixedR_nonzero

private theorem swap_not_identity : σ ≠ 𝟙 F₄ := by
  intro h
  have hc := congrArg (fun η => ((η.app X).app point).hom (1 : R₄)) h
  change s * 1 = 1 at hc
  have h01 := congrArg (fun a : R₄ => a 0 1) hc
  norm_num [s] at h01

private def swapRawReader : Ext.{1} (F₄.obj X) (F₄.obj X) 0 →+ R₄ :=
  ordinaryRawReader.comp ((Ext.mk₀ (σ.app X)).postcomp (F₄.obj X) (add_zero 0))

private theorem swap_source_zero (z : Ext.{0} X X 0) :
    swapRawReader ((z.mapExactFunctor F₄).comp (Ext.mk₀ (σ.app X)) (add_zero 0)) = 0 := by
  change ordinaryRawReader
    (((z.mapExactFunctor F₄).comp (Ext.mk₀ (σ.app X)) (add_zero 0)).comp
      (Ext.mk₀ (σ.app X)) (add_zero 0)) = 0
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  have hi : σ.app X ≫ σ.app X = 𝟙 (F₄.obj X) := by
    have h := congrArg (fun η => η.app X) (coefficient₄_comp s s)
    simpa only [NatTrans.comp_app, s_square, coefficient₄_one] using h
  rw [hi, Ext.comp_mk₀_id]
  exact ordinary_source_zero z

private def swapReader : MixedCokernel σ X X 0 →+ R₄ :=
  mixedDesc σ X X 0 swapRawReader swap_source_zero

private abbrev kernelTargetClass : MixedCokernel σ X X 0 := fromLeft σ X X 0 ordinaryB

private theorem kernelTarget_value : swapReader kernelTargetClass = b * s - s * b := by
  rw [kernelTargetClass, fromLeft_mk, swapReader, mixedDesc_mk]
  change ordinaryRawReader
    (((Ext.mk₀ (β.app X)).comp (Ext.mk₀ (σ.app X)) (add_zero 0)).comp
      (Ext.mk₀ (σ.app X)) (add_zero 0)) = _
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  have hi : (β.app X ≫ σ.app X) ≫ σ.app X = β.app X := by
    have hs : σ.app X ≫ σ.app X = 𝟙 (F₄.obj X) := by
      have h := congrArg (fun η => η.app X) (coefficient₄_comp s s)
      simpa only [NatTrans.comp_app, s_square, coefficient₄_one] using h
    rw [Category.assoc, hs, Category.comp_id]
  rw [hi]
  exact ordinaryB_value

private theorem kernelTarget_nonzero : kernelTargetClass ≠ 0 := by
  intro h
  have hv := kernelTarget_value
  rw [h, swapReader.map_zero] at hv
  exact b_s_noncommuting (sub_eq_zero.mp hv.symm)

private abbrev f := (fromLeftFamily α 0).app P
private abbrev g := (extendRightFamily σ β 0 ≫
  eqToHom (congrArg (fun a => mixedFamily a 0) actual_square.symm)).app P
private abbrev square := sourceRectangleArrowAt α τ σ β actual_square 0 P

private def integerClass : AddCommGrpCat.of (ULift.{1} ℤ) ⟶ (family F₄ 0).obj P :=
  AddCommGrpCat.ofHom
    { toFun k := k.down • ordinaryB
      map_zero' := zero_zsmul ordinaryB
      map_add' k l := by simp only [add_zsmul] }

private theorem integerClass_killed : integerClass ≫ f = 0 := by
  apply AddCommGrpCat.ext
  intro k
  change fromLeft α X X 0 (k.down • ordinaryB) = 0
  rw [map_zsmul, ordinaryB_killed, zsmul_zero]

private def kernelGenerator : AddCommGrpCat.of (ULift.{1} ℤ) ⟶ kernel f :=
  kernel.lift f integerClass integerClass_killed

private theorem kernelGenerator_value : (kernel.ι f).hom (kernelGenerator.hom 1) = ordinaryB := by
  have h := ConcreteCategory.congr_hom (kernel.lift_ι f integerClass integerClass_killed) 1
  simpa only [ConcreteCategory.comp_apply, integerClass, one_zsmul] using h

private def kernelComparison : kernel f ⟶ kernel g :=
  kernel.map f g square.left square.right square.w.symm

private theorem kernelComparison_value :
    (kernel.ι g).hom (kernelComparison.hom (kernelGenerator.hom 1)) = kernelTargetClass := by
  have h : kernelComparison ≫ kernel.ι g = kernel.ι f ≫ square.left := by
    simp only [kernelComparison, kernel.map, kernel.lift_ι]
  have hv := ConcreteCategory.congr_hom h (kernelGenerator.hom 1)
  simpa only [ConcreteCategory.comp_apply, kernelGenerator_value] using hv

private theorem kernelComparison_nonzero : kernelComparison.hom (kernelGenerator.hom 1) ≠ 0 := by
  intro h
  have hv := kernelComparison_value
  rw [h, map_zero] at hv
  exact kernelTarget_nonzero hv.symm

private def thetaRawReader : Ext.{1} (F₄.obj X) (F₄.obj X) 0 →+ R₄ := mixedRawReader b

private theorem theta_source_zero (z : Ext.{0} X X 0) :
    thetaRawReader ((z.mapExactFunctor F₄).comp (Ext.mk₀ ((α ≫ τ).app X)) (add_zero 0)) = 0 := by
  have he : α ≫ τ = coefficient₄ (s * r) := coefficient₄_comp r s
  rw [he]
  exact mixed_source_zero b (s * r) (by rw [mul_assoc, r_b_zero, mul_zero]) z

private def thetaReader : MixedCokernel (α ≫ τ) X X 0 →+ R₄ :=
  mixedDesc (α ≫ τ) X X 0 thetaRawReader theta_source_zero

private abbrev ordinarySwap : Cokernel F₄ X X 0 := Ext.mk₀ (τ.app X)
private def imagePoint : CategoryTheory.Limits.image f :=
  (factorThruImage f).hom ordinarySwap
private def imageComparison : CategoryTheory.Limits.image f ⟶ CategoryTheory.Limits.image g :=
  CategoryTheory.Limits.image.map square

private theorem imageComparison_value :
    thetaReader ((CategoryTheory.Limits.image.ι g).hom (imageComparison.hom imagePoint)) = b := by
  have h := ConcreteCategory.congr_hom
    (CategoryTheory.Limits.image.map_ι square) imagePoint
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  have hf := ConcreteCategory.congr_hom (image.fac f) ordinarySwap
  change thetaReader (extendRight α τ X X 0
    ((CategoryTheory.Limits.image.ι f).hom ((factorThruImage f).hom ordinarySwap))) = b
  rw [← ConcreteCategory.comp_apply, hf]
  rw [fromLeft_mk, extendRight_mk, thetaReader, mixedDesc_mk,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, native_mk_read]
  change s * (r * (s * b)) = b
  calc
    s * (r * (s * b)) = (s * r * s) * b := by simp only [mul_assoc]
    _ = b * b := rfl
    _ = b := b_square

private theorem imageComparison_nonzero : imageComparison.hom imagePoint ≠ 0 := by
  intro h
  have hv := imageComparison_value
  rw [h, map_zero, thetaReader.map_zero] at hv
  exact b_nonzero hv.symm

private def lowerRawReader : Ext.{1} (F₄.obj X) (F₄.obj X) 0 →+ R₄ :=
  (leftMul b).comp (mixedRawReader b)

private theorem lower_source_zero (z : Ext.{0} X X 0) :
    lowerRawReader ((z.mapExactFunctor F₄).comp (Ext.mk₀ (α.app X)) (add_zero 0)) = 0 := by
  change b * mixedRawReader b
    ((z.mapExactFunctor F₄).comp (Ext.mk₀ (α.app X)) (add_zero 0)) = 0
  rw [mixed_source_zero b r r_b_zero, mul_zero]

private def lowerReader : MixedCokernel α X X 0 →+ R₄ :=
  mixedDesc α X X 0 lowerRawReader lower_source_zero

private def lowerReaderLifted : MixedCokernel α X X 0 →+ ULift.{1} R₄ :=
  (AddEquiv.ulift.symm : R₄ ≃+ ULift.{1} R₄).toAddMonoidHom.comp lowerReader

private theorem lowerReader_kills_f : f ≫ AddCommGrpCat.ofHom lowerReaderLifted = 0 := by
  apply AddCommGrpCat.ext
  intro q
  apply ULift.ext
  change lowerReader (fromLeft α X X 0 q) = 0
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  rw [fromLeft_mk, lowerReader, mixedDesc_mk]
  obtain ⟨t, ht⟩ := (Ext.mk₀_bijective (F₄.obj X) (F₄.obj X)).surjective z
  rw [← ht, Ext.mk₀_comp_mk₀, native_mk_read]
  change b * (r * (t.app point).hom b) = 0
  rw [← mul_assoc, b_r_zero, zero_mul]

private def cokernelReader : cokernel f ⟶ AddCommGrpCat.of (ULift.{1} R₄) :=
  cokernel.desc f (AddCommGrpCat.ofHom lowerReaderLifted) lowerReader_kills_f

/-- The coefficient-valued readout of the lifted native cokernel descendant. -/
private abbrev cokernelReader.hom : cokernel f →+ R₄ :=
  (AddEquiv.ulift : ULift.{1} R₄ ≃+ R₄).toAddMonoidHom.comp
    (AddCommGrpCat.Hom.hom cokernelReader)

private def cokernelPoint : cokernel f := (cokernel.π f).hom mixedB

private theorem cokernelPoint_value : cokernelReader.hom cokernelPoint = b := by
  have h := congrArg ULift.down (ConcreteCategory.congr_hom
    (cokernel.π_desc f (AddCommGrpCat.ofHom lowerReaderLifted) lowerReader_kills_f) mixedB)
  change cokernelReader.hom cokernelPoint = lowerReader mixedB at h
  rw [h, lowerReader, mixedDesc_mk, native_mk_read]
  change b * (b * b) = b
  rw [b_square, b_square]

private theorem cokernelPoint_nonzero : cokernelPoint ≠ 0 := by
  intro h
  have hv := cokernelPoint_value
  rw [h, map_zero] at hv
  exact b_nonzero hv.symm

private def upperReader : MixedCokernel (α ≫ τ) X X 0 →+ R₄ :=
  (leftMul r).comp thetaReader

private def upperReaderLifted : MixedCokernel (α ≫ τ) X X 0 →+ ULift.{1} R₄ :=
  (AddEquiv.ulift.symm : R₄ ≃+ ULift.{1} R₄).toAddMonoidHom.comp upperReader

private theorem upperReader_kills_g : g ≫ AddCommGrpCat.ofHom upperReaderLifted = 0 := by
  apply AddCommGrpCat.ext
  intro q
  apply ULift.ext
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  have ht :
      ((eqToHom (congrArg (fun a => mixedFamily a 0) actual_square.symm)).app P).hom
        (z.comp (Ext.mk₀ (β.app X)) (add_zero 0) : MixedCokernel (σ ≫ β) X X 0) =
      (z.comp (Ext.mk₀ (β.app X)) (add_zero 0) : MixedCokernel (α ≫ τ) X X 0) :=
    transport_mk actual_square.symm _
  change upperReader
    (((eqToHom (congrArg (fun a => mixedFamily a 0) actual_square.symm)).app P).hom
      (extendRight σ β X X 0 (z : MixedCokernel σ X X 0))) = 0
  rw [extendRight_mk, ht, upperReader, thetaReader, mixedDesc_mk]
  obtain ⟨t, ht⟩ := (Ext.mk₀_bijective (F₄.obj X) (F₄.obj X)).surjective z
  rw [← ht, Ext.mk₀_comp_mk₀, native_mk_read]
  change r * (b * (t.app point).hom b) = 0
  rw [← mul_assoc, r_b_zero, zero_mul]

private def targetCokernelReader : cokernel g ⟶ AddCommGrpCat.of (ULift.{1} R₄) :=
  cokernel.desc g (AddCommGrpCat.ofHom upperReaderLifted) upperReader_kills_g

/-- The target coefficient readout of the lifted native cokernel descendant. -/
private abbrev targetCokernelReader.hom : cokernel g →+ R₄ :=
  (AddEquiv.ulift : ULift.{1} R₄ ≃+ R₄).toAddMonoidHom.comp
    (AddCommGrpCat.Hom.hom targetCokernelReader)

private def cokernelComparison : cokernel f ⟶ cokernel g :=
  cokernel.map f g square.left square.right square.w.symm

private theorem cokernelComparison_value :
    targetCokernelReader.hom (cokernelComparison.hom cokernelPoint) = s * b := by
  have hc : cokernel.π f ≫ cokernelComparison = square.right ≫ cokernel.π g := by
    simp only [cokernelComparison, cokernel.map, cokernel.π_desc]
  have hv := ConcreteCategory.congr_hom hc mixedB
  change cokernelComparison.hom cokernelPoint = (cokernel.π g).hom
    (extendRight α τ X X 0 mixedB) at hv
  rw [hv]
  have hd := congrArg ULift.down (ConcreteCategory.congr_hom
    (cokernel.π_desc g (AddCommGrpCat.ofHom upperReaderLifted) upperReader_kills_g)
    (extendRight α τ X X 0 mixedB))
  change targetCokernelReader.hom ((cokernel.π g).hom
    (extendRight α τ X X 0 mixedB)) = upperReader (extendRight α τ X X 0 mixedB) at hd
  rw [hd, extendRight_mk, upperReader, thetaReader, mixedDesc_mk,
    Ext.mk₀_comp_mk₀, native_mk_read]
  change r * (s * (b * b)) = s * b
  rw [b_square]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b, r, s, Matrix.mul_apply, Fin.sum_univ_two]

private theorem cokernelComparison_nonzero : cokernelComparison.hom cokernelPoint ≠ 0 := by
  intro h
  have hv := cokernelComparison_value
  rw [h, map_zero] at hv
  have h01 := congrArg (fun a : R₄ => a 0 1) hv
  norm_num [b, r, s, Matrix.mul_apply, Fin.sum_univ_two] at h01

example : mixedB ≠ 0 ∧ mixedR ≠ 0 ∧ swapImage = mixedR ∧ swapImage ≠ 0 ∧
    readerB swapImage = r ∧ σ ≠ 𝟙 F₄ ∧ ordinaryB ≠ 0 ∧
    fromLeft α X X 0 ordinaryB = 0 ∧ kernelTargetClass ≠ 0 ∧
    kernelComparison.hom (kernelGenerator.hom 1) ≠ 0 ∧
    imageComparison.hom imagePoint ≠ 0 ∧ cokernelPoint ≠ 0 ∧
    cokernelComparison.hom cokernelPoint ≠ 0 ∧
    targetCokernelReader.hom (cokernelComparison.hom cokernelPoint) = s * b ∧
    (α ≫ τ = σ ≫ β) ∧ (α ≫ τ ≠ σ ≫ α) :=
  ⟨mixedB_nonzero, mixedR_nonzero, swapImage_eq, swapImage_nonzero,
    by rw [swapImage_eq, mixedR_value], swap_not_identity, ordinaryB_nonzero,
    ordinaryB_killed, kernelTarget_nonzero, kernelComparison_nonzero,
    imageComparison_nonzero, cokernelPoint_nonzero, cokernelComparison_nonzero,
    cokernelComparison_value, actual_square, bad_square⟩

end BivariantMatrixObstructionTests
