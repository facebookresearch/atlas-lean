/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductArrowMonoEpiCriteria
public import MathlibExt.CategoryTheory.Limits.OriginalMonoKernelComparisonCriterion
public import MathlibExt.CategoryTheory.Limits.OriginalEpiCokernelComparisonCriterion

/-!
# Exact product-component criteria for native comparison preservation

For original mono f and coefficient F:A→C×D, native kernelComparison(f,F)
is Iso iff F(f) is mono, hence iff both original component maps are mono.
First projection comparison is Iso iff the first component is mono; the
missing condition is therefore monicity of the actual dropped map, weaker
than local-zero Hom recovery. The epi/cokernel dual uses dropped-map epi.
This keeps global nonfaithfulness and native comparison directions explicit,
without expected comparison or kernel/cokernel-model premises.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uA vA uC vC uD vD

variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [Abelian (C × D)]
  (F : A ⥤ C × D) [F.PreservesZeroMorphisms]
  [(CategoryTheory.Prod.fst C D).PreservesZeroMorphisms]
  [(CategoryTheory.Prod.snd C D).PreservesZeroMorphisms]
  {X Y : A} (f : X ⟶ Y)

/-- **The original product kernel comparison is invertible exactly when both component maps are mono.**
For original mono f, native comparison criterion gives IsIso κF iff Mono F(f).
The exact product-arrow criterion makes this equivalent to Mono(Ff).1 and
Mono(Ff).2. No local-zero condition, faithful projection or expected kernel
comparison/model outcome is assumed.

Source: derived here.
-/
theorem product_kernelComparison_isIso_iff_components [Mono f] [HasKernel f] :
    IsIso (kernelComparison f F) ↔ Mono (F.map f).1 ∧ Mono (F.map f).2 := by
  rw [isIso_kernelComparison_iff_mono_map, mono_product_arrow_iff]

/-- **The original product cokernel comparison is invertible exactly when both component maps are epi.**
For original epi f, native κF Iso is equivalent to Epi F(f), and native
product-arrow component tests give exactly Epi(Ff).1 and Epi(Ff).2. This
keeps the actual native coker(Ff)→F(coker f) direction and assumes no
expected quotient or component-comparison outcome.

Source: derived here.
-/
theorem product_cokernelComparison_isIso_iff_components [Epi f] [HasCokernel f] :
    IsIso (cokernelComparison f F) ↔ Epi (F.map f).1 ∧ Epi (F.map f).2 := by
  rw [isIso_cokernelComparison_iff_epi_map, epi_product_arrow_iff]

/-- **Invertibility after first projection plus the actual dropped mono map detects product kernel comparison.**
For original mono f, first projected comparison Iso means Mono(Ff).1.
Together with the actual original dropped map Mono(Ff).2, this is exactly
product κF Iso. The criterion is weaker than local-zero Hom reflection and
keeps outcomes as conclusions, not expected comparison fields.

Source: derived here.
-/
theorem product_kernelComparison_isIso_iff_fst_and_dropped_mono [Mono f] [HasKernel f] :
    IsIso (kernelComparison f F) ↔
      IsIso (kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)) ∧ Mono (F.map f).2 := by
  rw [product_kernelComparison_isIso_iff_components, isIso_kernelComparison_iff_mono_map]
  rfl

/-- **Invertibility after first projection plus the actual dropped epi map detects product cokernel comparison.**
For original epi f, first projected κ Iso means Epi(Ff).1. Combining it
with the original dropped map's Epi is exactly product κF Iso, without
local-zero, faithful projection or expected cokernel model hypotheses. The
criterion retains actual coefficient map order and native comparison endpoints.

Source: derived here.
-/
theorem product_cokernelComparison_isIso_iff_fst_and_dropped_epi [Epi f] [HasCokernel f] :
    IsIso (cokernelComparison f F) ↔
      IsIso (cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)) ∧ Epi (F.map f).2 := by
  rw [product_cokernelComparison_isIso_iff_components, isIso_cokernelComparison_iff_epi_map]
  rfl

end CategoryTheory.Limits
