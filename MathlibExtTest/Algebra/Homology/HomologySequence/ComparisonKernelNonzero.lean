/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernelMaps
public import MathlibExt.Algebra.Homology.HomologySequence.CutConnectingKernelNaturality
public import MathlibExtTest.Algebra.Homology.HomologySequence.ComparisonKernelFixture
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.Tactic.NormNum

/-!
# A nonzero comparison kernel over the integers

The identity two-term complex maps to the zero-differential two-term complex
by zero in degree zero and identity in degree one. Its preceding homology
cokernel has a class killed by this comparison. The source connecting map
reads its lifted kernel element as one.

Adding the identity square to itself gives a kernel map whose reader is two.
Composing those squares gives four. The connecting-kernel chart retains the
same value through its forward and inverse maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.HomologySequence.ComparisonKernel
open MathlibExtTest.HomologySequence.ComparisonKernelFixture

namespace MathlibExtTest.HomologySequence.ComparisonKernelNonzero

abbrev sourceSequence := sequence (𝟙 integral)
abbrev targetSequence := sequence (0 : integral ⟶ integral)

def middleMap : twoTerm (𝟙 integral) ⟶ twoTerm 0 :=
  ChainComplex.ofHom (fun n => match n with
    | 0 => 0
    | 1 => 𝟙 integral
    | _ + 2 => 0) (by
      intro n
      rcases n with _ | (_ | n) <;> simp [twoTerm, differential])

def comparison : sourceSequence ⟶ targetSequence where
  τ₁ := 0
  τ₂ := middleMap
  τ₃ := 𝟙 third
  comm₁₂ := by
    apply HomologicalComplex.from_single_hom_ext
    simp [sourceSequence, targetSequence, sequence, middleMap]
  comm₂₃ := by
    apply HomologicalComplex.to_single_hom_ext
    simp [sourceSequence, targetSequence, sequence, middleMap]

def targetMiddleCycle : integral ⟶ (twoTerm 0).cycles 1 :=
  (twoTerm 0).liftCycles (𝟙 integral) 0
    (shape.next_eq' (show shape.Rel 1 0 from rfl)) (by simp [twoTerm, differential])

def targetMiddleClass : integral ⟶ (twoTerm 0).homology 1 :=
  targetMiddleCycle ≫ (twoTerm 0).homologyπ 1

lemma targetMiddleClass_projection :
    targetMiddleClass ≫ HomologicalComplex.homologyMap (projection 0) 1 = thirdClass := by
  have h : targetMiddleCycle ≫ HomologicalComplex.cyclesMap (projection 0) 1 =
      thirdCycle := by
    apply (cancel_mono (third.iCycles 1)).1
    simp [targetMiddleCycle, thirdCycle, Category.assoc, HomologicalComplex.cyclesMap_i]
  simpa [targetMiddleClass, thirdClass, Category.assoc,
    HomologicalComplex.homologyπ_naturality] using
    congrArg (fun f => f ≫ third.homologyπ 1) h

def precedingClass : integral ⟶ cokernelTerm sourceSequence 1 :=
  thirdClass ≫ cokernel.π (HomologicalComplex.homologyMap sourceSequence.g 1)

lemma precedingClass_comparison_zero : precedingClass ≫ cokernelMap comparison 1 = 0 := by
  rw [precedingClass, Category.assoc, cokernelMap_π]
  change thirdClass ≫ HomologicalComplex.homologyMap (𝟙 third) 1 ≫
    cokernel.π (HomologicalComplex.homologyMap (projection 0) 1) = 0
  rw [HomologicalComplex.homologyMap_id, Category.id_comp,
    ← targetMiddleClass_projection, Category.assoc, cokernel.condition, Category.comp_zero]

def unitMap : integral ⟶ extraKernel comparison 1 :=
  kernel.lift (cokernelMap comparison 1) precedingClass precedingClass_comparison_zero

def unit : extraKernel comparison 1 := unitMap.hom 1

def reader : extraKernel comparison 1 ⟶ integral :=
  extraKernelReader comparison (sequence_shortExact (𝟙 integral)) 1 0 rfl ≫ firstReader

lemma unitMap_reader : unitMap ≫ reader = 𝟙 integral := by
  calc
    _ = precedingClass ≫ connectingDesc sourceSequence
        (sequence_shortExact (𝟙 integral)) 1 0 rfl ≫ firstReader := by
      simp only [unitMap, reader, extraKernelReader, Category.assoc, kernel.lift_ι_assoc]
    _ = (thirdClass ≫ (sequence_shortExact (𝟙 integral)).δ 1 0 rfl) ≫ firstReader := by
      simp only [precedingClass, Category.assoc, connectingDesc_π_assoc]
    _ = firstClass ≫ firstReader := by rw [source_connecting]
    _ = _ := firstClass_reader

theorem unit_read : reader.hom unit = 1 := by
  change (unitMap ≫ reader).hom 1 = 1
  rw [unitMap_reader]
  rfl

theorem unit_ne_zero : unit ≠ 0 := by
  intro h
  have hread := unit_read
  rw [h, map_zero] at hread
  norm_num at hread

def scalarSource : sourceSequence ⟶ sourceSequence := 𝟙 sourceSequence + 𝟙 sourceSequence
def scalarTarget : targetSequence ⟶ targetSequence := 𝟙 targetSequence + 𝟙 targetSequence

lemma scalar_square : comparison ≫ scalarTarget = scalarSource ≫ comparison := by
  simp only [scalarSource, scalarTarget, comp_add, add_comp, Category.comp_id, Category.id_comp]

def scalarMap : extraKernel comparison 1 ⟶ extraKernel comparison 1 :=
  extraKernelMap comparison comparison scalarSource scalarTarget scalar_square 1

lemma scalarMap_reader : scalarMap ≫ reader = reader ≫ (𝟙 integral + 𝟙 integral) := by
  have hscalar : HomologicalComplex.homologyMap scalarSource.τ₁ 0 =
      𝟙 (first.homology 0) + 𝟙 (first.homology 0) := by
    change (HomologicalComplex.homologyFunctor C shape 0).map (𝟙 first + 𝟙 first) = _
    simp only [Functor.map_add, Functor.map_id]
  calc
    _ = (scalarMap ≫
        extraKernelReader comparison (sequence_shortExact (𝟙 integral)) 1 0 rfl) ≫
          firstReader := (Category.assoc _ _ _).symm
    _ = (extraKernelReader comparison (sequence_shortExact (𝟙 integral)) 1 0 rfl ≫
        HomologicalComplex.homologyMap scalarSource.τ₁ 0) ≫ firstReader :=
      congrArg (fun f => f ≫ firstReader)
        (extraKernelMap_reader comparison comparison scalarSource scalarTarget scalar_square
          (sequence_shortExact (𝟙 integral)) (sequence_shortExact (𝟙 integral)) 1 0 rfl)
    _ = _ := by rw [hscalar]; simp only [reader, comp_add, add_comp,
      Category.comp_id, Category.id_comp]

lemma scalarMap_eq_twice : scalarMap = 𝟙 (extraKernel comparison 1) +
    𝟙 (extraKernel comparison 1) := by
  haveI : Mono (extraKernelReader comparison (sequence_shortExact (𝟙 integral)) 1 0 rfl) :=
    extraKernelReader_mono comparison (sequence_shortExact (𝟙 integral)) 1 0 rfl
  haveI : Mono firstReader := by dsimp [firstReader]; infer_instance
  haveI : Mono reader := by dsimp [reader]; infer_instance
  apply (cancel_mono reader).1
  rw [scalarMap_reader]
  simp only [comp_add, add_comp, Category.comp_id, Category.id_comp]

theorem scalarMap_unit_read : reader.hom (scalarMap.hom unit) = 2 := by
  rw [scalarMap_eq_twice]
  change reader.hom (unit + unit) = 2
  norm_num [map_add, unit_read]

theorem scalarMap_ne_identity : scalarMap ≠ 𝟙 (extraKernel comparison 1) := by
  intro h
  have hread := scalarMap_unit_read
  rw [h] at hread
  change reader.hom unit = 2 at hread
  rw [unit_read] at hread
  norm_num at hread

def compositeMap : extraKernel comparison 1 ⟶ extraKernel comparison 1 :=
  extraKernelMap comparison comparison (scalarSource ≫ scalarSource)
    (scalarTarget ≫ scalarTarget)
    (comparisonSquare_comp comparison comparison comparison scalarSource scalarTarget scalar_square
      scalarSource scalarTarget scalar_square) 1

theorem compositeMap_unit_read : reader.hom (compositeMap.hom unit) = 4 := by
  have h : compositeMap = scalarMap ≫ scalarMap :=
    extraKernelMap_comp comparison comparison comparison scalarSource scalarTarget scalar_square
      scalarSource scalarTarget scalar_square 1
  simp only [h, scalarMap_eq_twice]
  change reader.hom ((unit + unit) + (unit + unit)) = 4
  norm_num [map_add, unit_read]

def cutTransport : extraKernel comparison 1 ⟶ integral :=
  kernel.ι (cokernelMap comparison 1) ≫
    (CutObstruction.connectingDescKernelIso sourceSequence
      (sequence_shortExact (𝟙 integral)) 1 0 rfl).hom ≫
    CutObstruction.firstInclusionKernelMap scalarSource 0 ≫
    (CutObstruction.connectingDescKernelIso sourceSequence
      (sequence_shortExact (𝟙 integral)) 1 0 rfl).inv ≫
    connectingDesc sourceSequence (sequence_shortExact (𝟙 integral)) 1 0 rfl ≫ firstReader

lemma cutTransport_reader : cutTransport = scalarMap ≫ reader := by
  dsimp only [cutTransport]
  rw [CutObstruction.connectingDescKernelIso_inv_naturality_assoc scalarSource
    (sequence_shortExact (𝟙 integral)) (sequence_shortExact (𝟙 integral)) 1 0 rfl]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simpa [reader, scalarMap, Category.assoc] using
    (extraKernelMap_ι_assoc comparison comparison scalarSource scalarTarget scalar_square 1
      (connectingDesc sourceSequence (sequence_shortExact (𝟙 integral)) 1 0 rfl ≫ firstReader)).symm

example : unit ≠ 0 ∧ reader.hom unit = 1 ∧
    reader.hom (scalarMap.hom unit) = 2 ∧ scalarMap ≠ 𝟙 (extraKernel comparison 1) :=
  ⟨unit_ne_zero, unit_read, scalarMap_unit_read, scalarMap_ne_identity⟩

example : reader.hom (compositeMap.hom unit) = 4 ∧ cutTransport.hom unit = 2 := by
  refine ⟨compositeMap_unit_read, ?_⟩
  rw [cutTransport_reader]
  exact scalarMap_unit_read

end MathlibExtTest.HomologySequence.ComparisonKernelNonzero
