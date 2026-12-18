/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductProjectionLocalComparisonFailure
public import MathlibExtTest.Algebra.Homology.NonfaithfulProjectionZeroComponentTests
public import MathlibExtTest.Algebra.Homology.NonflatKernelComparisonNotIsoTests
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Actual nonflat comparison failure under a globally nonfaithful local-zero projection

Pair native E=extendScalars(ℤ→ZMod2) with the actual constant zero coefficient
functor. First projection from ModuleCat(Mod2)×ModuleCat(ℤ) need not be globally
faithful, but the paired image has zero second component and local original-Hom
recovery. Its original ×2 map has nonmono first component by the nonzero
native tensor witness, so the projected native kernel comparison remains non-epi.
The actual product projection and original module maps are retained, not a
faithful target or expected comparison model supplied as hypotheses.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace MathlibExtTest.NonfaithfulProjectionNonflatZeroComponent

open MathlibExtTest.NonflatCokernelComparisonKernelContrast

/-- **The original coefficient functor pairs nonflat extension with actual zero.**
For integral M, use native functor pairing (E(M),0) with constant zero
ModuleCat ℤ coefficient. This is the actual coefficient map (E(f),0),
retaining original integral source and nonflat Mod2 target modules without an
expected product kernel or comparison outcome.

Source: derived here.
-/
abbrev F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod 2) × ModuleCat.{0} ℤ :=
  E.prod' ((Functor.const (ModuleCat.{0} ℤ)).obj (0 : ModuleCat.{0} ℤ))

/-- **The actual paired coefficient has zero original dropped component.**
For original M, F(M).2 is the native zero integral module. Native IsZero
therefore supplies local incoming/outgoing product-projection map uniqueness
without assuming global projection faithfulness or an expected quotient model.

Source: derived here.
-/
theorem F_snd_isZero (M : ModuleCat.{0} ℤ) : IsZero (F.obj M).2 := isZero_zero _

/-- **The original paired multiplication-by-two coefficient map is not mono.**
For original f=×2, monicity of (E(f),0) would imply monicity of its first
component on original product arrows with zero second part. Evaluate the
actual native nonzero tensor witness in the first component to contradict
this, retaining the paired original maps rather than expected product-kernel conclusions.

Source: derived here.
-/
theorem paired_original_f_not_mono : ¬ Mono (F.map f) := by
  intro hm
  letI : Mono (F.map f) := hm
  have h : Mono (E.map f) := by
    constructor
    intro Z a b hab
    have hp : ((a, (0 : (0 : ModuleCat.{0} ℤ) ⟶ (0 : ModuleCat.{0} ℤ))) :
        (Z, (0 : ModuleCat.{0} ℤ)) ⟶ F.obj (ModuleCat.of ℤ ℤ)) =
        (b, (0 : (0 : ModuleCat.{0} ℤ) ⟶ (0 : ModuleCat.{0} ℤ))) := by
      apply (cancel_mono (F.map f)).mp
      apply Prod.ext
      · exact hab
      · simp
    exact congrArg Prod.fst hp
  exact original_image_not_mono h

/-- **The actual nonfaithful projection still detects the original nonflat comparison defect locally.**
For original f mono, paired F(f) nonmono and zero dropped component,
the sharp local original-Hom criterion forces the kernel comparison after
first projection non-epi. No global target faithful instance is assumed and
all original coefficient/product maps remain unchanged.

Source: derived here.
-/
theorem projected_original_kernelComparison_not_epi
    [Abelian (ModuleCat.{0} (ZMod 2) × ModuleCat.{0} ℤ)]
    [F.PreservesZeroMorphisms]
    [(CategoryTheory.Prod.fst (ModuleCat.{0} (ZMod 2)) (ModuleCat.{0} ℤ)).PreservesZeroMorphisms] :
    ¬ Epi (kernelComparison f
      (F ⋙ CategoryTheory.Prod.fst (ModuleCat.{0} (ZMod 2)) (ModuleCat.{0} ℤ))) := by
  letI : Mono f := (ModuleCat.mono_iff_injective f).mpr
    MathlibExtTest.SourceReindexNonflatCoefficientBoundary.u_injective
  exact kernelComparison_not_epi_after_prod_fst_of_local_zero F f
    (F_snd_isZero _) paired_original_f_not_mono

end MathlibExtTest.NonfaithfulProjectionNonflatZeroComponent
