/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelComparisonFunctorComposition
public import MathlibExtTest.Algebra.Homology.NonflatCokernelQuotientProjectionTests
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Actual iterated nonflat coefficients retain original cokernel comparisons

For original integral f=×2 and χ:ℤ→ZMod2, let E=extendScalars χ and
U=restrictScalars χ. The native cokernel comparison for E is invertible and
its source projection retains the original pure tensor z. The composite E⋙U
comparison factors through native κU at E(f) followed by U(κE), with no
assumed exactness of E or replacement cokernel model. The same original map
remains nonmonic after forgetting coefficients, preserving the nonflat witness.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonflatCokernelIteratedCoefficient

open CategoryTheory.Limits.WeightedKernel
open MathlibExtTest.SourceReindexNonflatCoefficientBoundary
open MathlibExtTest.NonflatCokernelComparisonKernelContrast

/-- **The actual reverse coefficient functor forgets the Mod2 scalar structure.**
For χ:ℤ→ZMod2, native restrictScalars χ maps Mod2 modules to original
integral modules with the same underlying additive carrier and maps. This
functor is not an assumed inverse or exact comparison model for E.

Source: derived here.
-/
abbrev U : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars χ

/-- **The actual iterated cokernel comparison has native two-stage normalization.**
For original f and E⋙U, native κ_(E⋙U) equals κU(Ef);U(κE).
This follows from the original native projection characteristics and retains
all actual cokernel objects and coefficient directions. No target isomorphism,
flatness or expected iterated comparison outcome is supplied as data.

Source: derived here.
-/
theorem iterated_cokernel_comparison :
    cokernelComparison f (E ⋙ U) =
      cokernelComparison (E.map f) U ≫ U.map (cokernelComparison f E) :=
  cokernelComparison_functor_comp E U f

/-- **The original nonzero tensor witness survives forgetting the coefficient structure.**
For the same original z∈E(ℤ), U leaves its carrier unchanged. Thus its
actual nonzero value remains nonzero in (E⋙U)(ℤ), with no faithful derived
comparison or expected tensor model premise.

Source: derived here.
-/
theorem original_z_nonzero_after_restrict :
    (z : (E ⋙ U).obj (ModuleCat.of ℤ ℤ)) ≠ 0 := z_ne_zero

/-- **The actual iterated coefficient map kills the same original nonzero witness.**
For E⋙U and f=×2, U.map(E.map f) has the same underlying map as
E.map f. It kills original z=1⊗1 while z remains nonzero. This
retains genuine nonflat kernel failure alongside native cokernel normalization,
without a coefficient-exactness or expected vanishing premise.

Source: derived here.
-/
theorem iterated_original_kernel_witness :
    (z : (E ⋙ U).obj (ModuleCat.of ℤ ℤ)) ≠ 0 ∧
      (E ⋙ U).map f z = 0 := ⟨z_ne_zero, extend_u_z_zero⟩

/-- **The actual iterated coefficient map remains noninjective on the original arrow.**
For f, both E and E⋙U retain the same actual underlying tensor map.
Original z and zero have equal image with z≠0, so the iterated map is
noninjective. Native cokernel comparison factorization does not imply arbitrary
kernel or mono preservation for this original nonflat coefficient sequence.

Source: derived here.
-/
theorem iterated_original_not_injective :
    ¬ Function.Injective ((E ⋙ U).map f) := by
  intro hi
  exact z_ne_zero (hi (by rw [extend_u_z_zero, map_zero]))

end MathlibExtTest.NonflatCokernelIteratedCoefficient
