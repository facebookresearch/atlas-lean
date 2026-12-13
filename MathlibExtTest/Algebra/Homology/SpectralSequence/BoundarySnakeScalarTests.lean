/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.BoundarySnakeFiveTerm
public import MathlibExtTest.Algebra.Homology.SpectralSequence.BoundaryReflectionCoverageTests
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.NormNum

/-!
# Original kernel classes in the native boundary snake diagram

The nonzero scalar-two quotient kernel class comes from the original
positive-stage class of four. Its native snake connecting value is the
cokernel class of the previously constructed target-boundary witness.
The boundary object vanishes here because the actual initial incoming
differential is zero, so this connecting value is zero. Scalar two's
middle map is not invertible. Scalar three has an explicit native inverse
on the same stage, earning its connecting kernel-cokernel isomorphism.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.BoundarySnakeScalar

open CategoryTheory Limits HomologicalComplex CategoryTheory.SpectralSequence
open CategoryTheory.SpectralSequence.ProductCancellation
open MathlibExtTest.ProductCancellationInteger (scalarHom scalarHom_apply)
open MathlibExtTest.PositiveStageCoefficient
open MathlibExtTest.BoundaryReflectionCoverage (targetBoundary targetBoundary_inclusion mappedValue)

local notation "S" => sequence ℤ ℤ (ZMod 8)
local notation "K" => S.page 2 le_rfl
local notation "s1" => initialPageStage S (0, 0) 1
local notation "ψ" c => positiveBoundaryQuotientSequenceMap (scalarHom c) (0, 0) 0
local notation "q2" => positiveStageKernelQuotientMap (scalarHom 2) (0, 0) 0
local notation "b2" => positiveStageBoundaryKernelMap (scalarHom 2) (0, 0) 0

def stageUnit : ModuleCat.of ℤ ℤ ⟶ s1.obj :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ s1.obj (stageValue 4))
def classUnit : ModuleCat.of ℤ ℤ ⟶ cokernel (kernel.ι s1.proj) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (finiteClass 4))

theorem classUnit_two_zero : classUnit ≫ q2 = 0 := by
  ext n
  change q2.hom (n • finiteClass 4) = 0
  rw [q2.hom.map_smul, scalar_two_class_four_zero, smul_zero]

def kernelUnit : ModuleCat.of ℤ ℤ ⟶ kernel q2 := kernel.lift q2 classUnit classUnit_two_zero
def kernelValue : kernel q2 := kernelUnit 1

theorem kernelValue_inclusion : kernel.ι q2 kernelValue = finiteClass 4 := by
  have h := congrArg (fun f => f (1 : ℤ)) (kernel.lift_ι q2 classUnit classUnit_two_zero)
  simpa [kernelValue, kernelUnit, classUnit, ModuleCat.comp_apply, LinearMap.toSpanSingleton_apply] using h

theorem kernelValue_ne_zero : kernelValue ≠ 0 := by
  intro h
  apply class_four_ne_zero
  rw [← kernelValue_inclusion, h]
  exact (kernel.ι q2).hom.map_zero

def boundaryUnit : ModuleCat.of ℤ ℤ ⟶ kernel s1.proj :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ targetBoundary)

theorem original_quotient_lift : stageUnit ≫ (positiveBoundaryQuotientSequence S (0, 0) 0).g =
    kernelUnit ≫ kernel.ι q2 := by
  rw [kernelUnit, kernel.lift_ι]
  ext n
  change (cokernel.π (kernel.ι s1.proj)).hom (n • stageValue 4) = n • finiteClass 4
  rw [(cokernel.π (kernel.ι s1.proj)).hom.map_smul]
  rfl

theorem original_boundary_lift : boundaryUnit ≫ (positiveBoundaryQuotientSequence S (0, 0) 0).f =
    stageUnit ≫ (ψ 2).τ₂ := by
  ext n
  change (kernel.ι s1.proj).hom (n • targetBoundary) =
    (initialPageStageMap (scalarHom 2) (0, 0) 1).hom.hom (n • stageValue 4)
  rw [(kernel.ι s1.proj).hom.map_smul,
    (initialPageStageMap (scalarHom 2) (0, 0) 1).hom.hom.map_smul, targetBoundary_inclusion]
  rfl

theorem connecting_original_formula : kernelUnit ≫ positiveBoundaryConnecting (scalarHom 2) (0, 0) 0 =
    boundaryUnit ≫ cokernel.π b2 :=
  ShortComplex.canonicalSnakeConnecting_eq (ψ 2)
    (positiveBoundaryQuotientSequence_shortExact S (0, 0) 0)
    (positiveBoundaryQuotientSequence_shortExact S (0, 0) 0)
    kernelUnit stageUnit boundaryUnit original_quotient_lift original_boundary_lift

theorem connecting_original_value : positiveBoundaryConnecting (scalarHom 2) (0, 0) 0 kernelValue =
    cokernel.π b2 targetBoundary := by
  have h := congrArg (fun f => f (1 : ℤ)) connecting_original_formula
  simpa [kernelValue, boundaryUnit, ModuleCat.comp_apply, LinearMap.toSpanSingleton_apply] using h

theorem stage_projection_isIso : IsIso s1.proj := by
  have hπ : IsIso (K.homologyπ (0, 0)) :=
    ShortComplex.isIso_homologyπ (K.sc (0, 0)) (top_incoming_eq_zero ℤ ℤ (ZMod 8) 2 le_rfl 0)
  letI := hπ
  rw [← initialPageStageOneCyclesIso_proj S (0, 0)]
  infer_instance

theorem original_boundary_isZero : IsZero (kernel s1.proj) := by
  letI := stage_projection_isIso
  exact isZero_kernel_of_mono _

theorem connecting_original_value_zero :
    positiveBoundaryConnecting (scalarHom 2) (0, 0) 0 kernelValue = 0 := by
  rw [connecting_original_value]
  haveI := ModuleCat.subsingleton_of_isZero original_boundary_isZero
  have h : targetBoundary = 0 := Subsingleton.elim _ _
  rw [h]
  exact (cokernel.π b2).hom.map_zero

theorem connecting_two_not_mono : ¬ Mono (positiveBoundaryConnecting (scalarHom 2) (0, 0) 0) := by
  intro h
  apply kernelValue_ne_zero
  apply (ModuleCat.mono_iff_injective (positiveBoundaryConnecting (scalarHom 2) (0, 0) 0)).mp h
  change (positiveBoundaryConnecting (scalarHom 2) (0, 0) 0).hom kernelValue =
    (positiveBoundaryConnecting (scalarHom 2) (0, 0) 0).hom 0
  rw [(positiveBoundaryConnecting (scalarHom 2) (0, 0) 0).hom.map_zero]
  exact connecting_original_value_zero

theorem scalar_two_middle_not_isIso : ¬ IsIso (ψ 2).τ₂ := by
  intro h
  letI := h
  have hb : b2 = 𝟙 _ := original_boundary_isZero.eq_of_src _ _
  haveI : IsIso b2 := by rw [hb]; infer_instance
  exact positive_scalar_two_not_mono
    (mono_positiveQuotient_of_epi_boundary_mono_stage (scalarHom 2) (0, 0) 0)

private theorem page_three_nine (x : (S.page 3 (by omega)).X (0, 0)) : (9 : ℤ) • x = x := by
  change (9 : ℤ) • (show Cell ℤ (ZMod 8) 1 0 0 from x) = x
  apply Prod.ext
  · funext hp hq j
    norm_num [zsmul_eq_mul]
  · apply Prod.ext
    · funext hp hq hk
      exfalso
      exact (lt_irrefl (0 : ℤ)) hq.down
    · apply Prod.ext
      · funext hp hq hk
        have := hp.down
        exfalso
        omega
      · funext hs hp
        have := hs.down
        exfalso
        omega

theorem scalar_three_page_isIso : IsIso (((scalarHom 3).hom 3 (by omega)).f (0, 0)) := by
  let f := ((scalarHom 3).hom 3 (by omega)).f (0, 0)
  have hf : f ≫ f = 𝟙 _ := by
    ext x
    change f (f x) = x
    rw [scalarHom_apply, scalarHom_apply, smul_smul]
    simpa using page_three_nine x
  exact ⟨⟨f, hf, hf⟩⟩

theorem scalar_three_middle_isIso : IsIso (ψ 3).τ₂ := by
  letI := stage_projection_isIso
  letI := scalar_three_page_isIso
  let f := ((scalarHom 3).hom 3 (by omega)).f (0, 0)
  have h : (ψ 3).τ₂ = s1.proj ≫ f ≫ inv s1.proj := by
    apply (cancel_mono s1.proj).1
    simp only [positiveBoundaryQuotientSequenceMap, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, initialPageStageMap_proj]
  rw [h]
  infer_instance

example : (positiveBoundaryFiveTerms (scalarHom 2) (0, 0) 0).Exact := positiveBoundaryFiveTerms_exact _ _ _
example : kernelValue ≠ 0 := kernelValue_ne_zero
example : positiveBoundaryConnecting (scalarHom 2) (0, 0) 0 kernelValue = 0 := connecting_original_value_zero
example : Nonempty (kernel (positiveStageKernelQuotientMap (scalarHom 3) (0, 0) 0) ≅
    cokernel (positiveStageBoundaryKernelMap (scalarHom 3) (0, 0) 0)) := by
  letI := scalar_three_middle_isIso
  exact ⟨positiveBoundaryConnectingIso (scalarHom 3) (0, 0) 0⟩

end MathlibExtTest.BoundarySnakeScalar
