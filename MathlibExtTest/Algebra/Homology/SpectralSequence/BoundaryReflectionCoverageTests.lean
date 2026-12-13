/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.BoundaryQuotientExactness
public import MathlibExtTest.Algebra.Homology.SpectralSequence.PositiveStageCoefficientTests
public import Mathlib.Tactic.NormNum

/-!
# Failure of boundary reflection and finite cycle/boundary coverage

The original positive-stage class of four is nonzero. Its representative
does not lie in the source projection-kernel image, but scalar two maps it
into the target kernel image. The actual boundary-reflection sequence is
therefore not exact. Scalar two also fails finite cycle/boundary coverage,
detected by the odd target residue. Scalar three covers the same quotient
by its explicit inverse on the original page-three coordinates.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.BoundaryReflectionCoverage

open CategoryTheory Limits HomologicalComplex CategoryTheory.SpectralSequence
open CategoryTheory.SpectralSequence.ProductCancellation
open MathlibExtTest.ProductCancellationInteger (scalarHom scalarHom_apply raw3 read3)
open MathlibExtTest.PositiveStageCoefficient

local notation "S" => sequence ℤ ℤ (ZMod 8)
local notation "s1" => initialPageStage S (0, 0) 1
local notation "χ1" => initialPageStageKernelQuotientIso S (0, 0) 1
local notation "m" c => (initialPageStageMap (scalarHom c) (0, 0) 1).hom
local notation "q" c => positiveStageKernelQuotientMap (scalarHom c) (0, 0) 0

theorem source_not_boundary : ¬ ∃ x : kernel s1.proj, kernel.ι s1.proj x = stageValue 4 := by
  rintro ⟨x, hx⟩
  apply class_four_ne_zero
  change cokernel.π (kernel.ι s1.proj) (stageValue 4) = 0
  rw [← hx]
  have h := congrArg (fun f => f x) (cokernel.condition (kernel.ι s1.proj))
  simpa only [ModuleCat.comp_apply] using h

def mappedValue : s1.obj := m 2 (stageValue 4)

theorem mapped_cokernel_zero : cokernel.π (kernel.ι s1.proj) mappedValue = 0 := by
  have h := congrArg (fun f => f (stageValue 4))
    (positiveStageKernelQuotientMap_π (scalarHom 2) (0, 0) 0)
  simp only [ModuleCat.comp_apply] at h
  change q 2 (finiteClass 4) = cokernel.π (kernel.ι s1.proj) mappedValue at h
  rw [scalar_two_class_four_zero] at h
  exact h.symm

theorem mapped_projection_zero : s1.proj mappedValue = 0 := by
  have h := congrArg (fun f => f mappedValue) (initialPageStageKernelQuotientIso_π S (0, 0) 1)
  simp only [ModuleCat.comp_apply] at h
  rw [mapped_cokernel_zero] at h
  simpa using h.symm

def mappedUnit : ModuleCat.of ℤ ℤ ⟶ s1.obj :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ s1.obj mappedValue)

private theorem mappedUnit_projection : mappedUnit ≫ s1.proj = 0 := by
  ext n
  change s1.proj.hom (n • mappedValue) = 0
  rw [s1.proj.hom.map_smul, mapped_projection_zero, smul_zero]

def targetBoundary : kernel s1.proj :=
  (kernel.lift s1.proj mappedUnit (by exact mappedUnit_projection)) 1

theorem targetBoundary_inclusion : kernel.ι s1.proj targetBoundary = mappedValue := by
  have h := congrArg (fun f => f (1 : ℤ))
    (kernel.lift_ι s1.proj mappedUnit mappedUnit_projection)
  simpa [targetBoundary, mappedUnit, ModuleCat.comp_apply, LinearMap.toSpanSingleton_apply] using h

theorem mapped_in_target_boundary : ∃ x : kernel s1.proj, kernel.ι s1.proj x = mappedValue :=
  ⟨targetBoundary, targetBoundary_inclusion⟩

theorem reflection_not_exact : ¬ (positiveBoundaryReflectionSequence (scalarHom 2) (0, 0) 0).Exact := by
  intro h
  exact positive_scalar_two_not_mono
    ((mono_positiveQuotient_iff_boundary_reflection (scalarHom 2) (0, 0) 0).2 h)

theorem map_two_read (x : cokernel (kernel.ι s1.proj)) :
    readFinite (q 2 x) = (2 : ZMod 8) * readFinite x := by
  have h := congrArg (fun f => read3 (f x))
    (positiveStageKernelQuotientMap_chart (scalarHom 2) (0, 0) 0)
  simp only [ModuleCat.comp_apply] at h
  rw [scalarHom_apply] at h
  simpa [readFinite, read3, zsmul_eq_mul] using h

theorem scalar_two_not_epi : ¬ Epi (q 2) := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (q 2)).1 h (finiteClass 1)
  have hr := congrArg readFinite hx
  rw [map_two_read, finiteClass_read] at hr
  have impossible : ∀ a : ZMod 8, (2 : ZMod 8) * a ≠ 1 := by decide
  exact impossible (readFinite x) hr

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

theorem scalar_three_page_epi : Epi (((scalarHom 3).hom 3 (by omega)).f (0, 0)) := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro x
  refine ⟨(3 : ℤ) • x, ?_⟩
  rw [scalarHom_apply, smul_smul]
  simpa using page_three_nine x

theorem scalar_three_quotient_epi : Epi (q 3) :=
  (epi_positiveQuotient_iff_page (scalarHom 3) (0, 0) 0).2 scalar_three_page_epi

def finiteCoverage (c : ℤ) : s1.obj ⊞ kernel s1.proj ⟶ s1.obj :=
  biprod.desc (m c) (kernel.ι s1.proj)

theorem quotient_epi_iff_finite_coverage (c : ℤ) : Epi (q c) ↔ Epi (finiteCoverage c) := by
  rw [finiteCoverage, ← epi_comp_cokernel_iff_epi_coverage]
  constructor
  · intro h
    letI := h
    rw [← positiveStageKernelQuotientMap_π]
    infer_instance
  · intro h
    letI := h
    exact epi_of_epi_fac (positiveStageKernelQuotientMap_π (scalarHom c) (0, 0) 0)

example : ¬ Epi (finiteCoverage 2) := by
  intro h
  exact scalar_two_not_epi ((quotient_epi_iff_finite_coverage 2).2 h)

example : Epi (finiteCoverage 3) := (quotient_epi_iff_finite_coverage 3).1 scalar_three_quotient_epi

example : ¬ (positiveBoundaryReflectionSequence (scalarHom 2) (0, 0) 0).Exact := reflection_not_exact

end MathlibExtTest.BoundaryReflectionCoverage
