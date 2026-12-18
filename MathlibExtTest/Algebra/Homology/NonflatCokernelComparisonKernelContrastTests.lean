/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CoefficientRetractCokernelComparisons
public import MathlibExtTest.Algebra.Homology.SourceReindexNonflatCoefficientBoundaryTests
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Actual nonflat scalar extension preserves cokernels while failing an original kernel

For χ:ℤ→ZMod2 and original u=×2, native extendScalars χ is a left
adjoint and therefore preserves the actual cokernel of u. Its canonical cokernel
comparison is an isomorphism. The same coefficient functor sends injective u
to a map killing nonzero original z=1⊗1, so it cannot preserve the original
zero kernel. This gives a genuine kernel/cokernel contrast on actual original
maps, with no expected comparison-model or nonflatness outcome premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonflatCokernelComparisonKernelContrast

open MathlibExtTest.SourceReindexNonflatCoefficientBoundary

/-- **The actual integral arrow is the original multiplication-by-two module map.**
Use f=ModuleCat.ofHom u on the original integral module. Actual arithmetic
proved u injective, while its scalar extension kills the original nonzero
pure tensor z. These same original maps are used by native kernel/cokernel comparisons.

Source: derived here.
-/
abbrev f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom u

/-- **The actual nonflat coefficient functor is native extension to ZMod2.**
For canonical χ:ℤ→ZMod2, E=extendScalars χ is the native tensor coefficient
functor. Its original left-adjoint instance is used for cokernel preservation;
no exactness, arbitrary-kernel or expected comparison result is assumed.

Source: derived here.
-/
abbrev E : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod 2) := ModuleCat.extendScalars χ

/-- **The actual coefficient preserves the original multiplication-by-two cokernel.**
Native extendRestrictScalarsAdj makes E a left adjoint and preserves all
colimits of its indicated original diagram, including parallelPair(f,0). This
proves actual cokernel preservation for f despite genuine failure of its
kernel/mono preservation; no expected exactness or quotient model is supplied.

Source: derived here.
-/
noncomputable instance preserves_original_cokernel :
    PreservesColimit (parallelPair f 0) E := inferInstance

/-- **The native actual cokernel comparison of the nonflat coefficient is an isomorphism.**
For f=×2 and actual E, the preserved original cokernel gives native
PreservesCokernel.iso and IsIso(cokernelComparison f E). The original direction
is coker(Ef)→E(coker f); no chosen quotient model or expected comparison
isomorphism is used as a premise.

Source: derived here.
-/
noncomputable instance original_cokernel_comparison_iso : IsIso (cokernelComparison f E) :=
  inferInstance

/-- **The actual original coefficient image still kills a nonzero native tensor.**
For actual E and f, the same original z=1⊗1 is nonzero and E(f)(z)=0.
Both facts were earned from the native tensor balance and unitor, so this
obstruction is not assumed from an abstract nonflatness or target-model hypothesis.

Source: derived here.
-/
theorem original_nonzero_kernel_witness : z ≠ 0 ∧ E.map f z = 0 :=
  ⟨z_ne_zero, extend_u_z_zero⟩

/-- **The actual coefficient image of the original injective map is not monic.**
For E and f, native ModuleCat monicity is original injectivity. The actual
nonzero z mapped to zero contradicts that property. This concrete kernel
failure coexists with native cokernel-comparison isomorphism on the same original
arrow, so no exactness or arbitrary-kernel preservation of E is asserted.

Source: derived here.
-/
theorem original_image_not_mono : ¬ Mono (E.map f) := by
  intro h
  exact extend_u_not_injective ((ModuleCat.mono_iff_injective (E.map f)).mp h)

/-- **The original kernel/cokernel comparison contrast is genuine for the same coefficient.**
For E,f, native cokernelComparison is invertible while E(f) is nonmonic
and kills the actual nonzero z. The simultaneous original facts constrain
coefficient transport hypotheses: cokernel preservation alone cannot supply original
kernel or first-arrow preservation in sequence comparisons.

Source: derived here.
-/
theorem cokernel_iso_and_nonflat_kernel_failure :
    Nonempty (cokernel (E.map f) ≅ E.obj (cokernel f)) ∧ ¬ Mono (E.map f) ∧ z ≠ 0 :=
  ⟨⟨asIso (cokernelComparison f E)⟩, original_image_not_mono, z_ne_zero⟩

end MathlibExtTest.NonflatCokernelComparisonKernelContrast
