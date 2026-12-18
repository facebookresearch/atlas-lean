/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyModelLaws
public import MathlibExtTest.CategoryTheory.Abelian.MappedCoefficientPositiveKernelCokernelZModFour
public import MathlibExtTest.CategoryTheory.Abelian.ExactCoefficientIndependentWorldZModFour

/-!
# Genuine positive integral exact images of homology kernel and cokernel models

The published positive kernel relative quotient has a nonzero scalar-two class
and is intrinsically nonflat over the integers. Actual identity exact transport
preserves that class by the proved original model law. The native universe-zero
to universe-one exact functor also gives its actual kernel-model image and keeps
the original scalar annihilation; no nonzero target image is assumed or asserted.
The original positive target cycle gives the corresponding identity cokernel class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
open MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceKernelZModFourBoundary
open MathlibExtTest.CoefficientHomologyPositiveIntegralZModFour
open MathlibExtTest.MappedCoefficientPositiveKernelCokernelZModFour

namespace MathlibExtTest.ExactMappedPositiveKernelModelsZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives
local instance : HasExt.{1} (ModuleCat.{1} R) := CategoryTheory.hasExt_of_enoughProjectives

abbrev worldLift :=
  MathlibExtTest.ExactCoefficientIndependentWorldZModFour.actualExactFunctor

/-- **The actual identity exact functor has the original positive kernel-model image.**
For every `n`, its value is the actual exact identity map of the published nonzero
positive relative kernel class, with the same original source complex and module action.

Source: actual identity exact kernel-model map and the published positive kernel quotient class.
-/
def identityPositiveKernelImage (n : ℕ) :
    coefficientKilledCycles leftRetract twiceComplexMap (n + 1) ⧸
      coefficientKilledBoundaries leftRetract twiceComplexMap (n + 1) :=
  exactMappedKernelModelMap (𝟭 (ModuleCat R)) leftRetract twiceComplexMap (n + 1)
    (positiveKernelQuotientClass n)

/-- **The actual identity exact image is the same original positive kernel class.**
For every `n`, identity exact transport retains the original cycle/boundary class.
This equality is an earned model law, not a target image assumption.

Source: the proved original exact identity kernel-model law.
-/
theorem identityPositiveKernelImage_eq (n : ℕ) :
    identityPositiveKernelImage n = positiveKernelQuotientClass n :=
  exactMappedKernelModelMap_id leftRetract twiceComplexMap (n + 1) _

/-- **The actual identity exact image of the original kernel class is nonzero.**
For every `n`, the image equals the published original nonzero positive relative class.

Source: earned identity model image and the actual positive kernel quotient witness.
-/
theorem identityPositiveKernelImage_nonzero (n : ℕ) : identityPositiveKernelImage n ≠ 0 := by
  rw [identityPositiveKernelImage_eq]
  exact positiveKernelQuotientClass_nonzero n

/-- **The actual identity exact kernel image is killed by the original scalar two.**
For every `n`, its original coefficient action is the published integral relative
quotient action, and `2` annihilates the actual positive identity image.

Source: earned identity kernel model law and the original scalar-two positive class.
-/
theorem identityPositiveKernelImage_two_zero (n : ℕ) :
    (2 : ℤ) • identityPositiveKernelImage n = 0 := by
  rw [identityPositiveKernelImage_eq]
  exact positiveKernelQuotientClass_two_zero n

/-- **The actual identity exact kernel-model carrier remains intrinsically nonflat.**
For every `n`, its original relative quotient has the published nonzero scalar-two
class, which proves nonflatness of this actual integral source/identity-target module.

Source: the published actual positive relative-kernel module nonflatness theorem.
-/
theorem identityKernelCarrier_nonflat (n : ℕ) :
    ¬ Module.Flat ℤ (coefficientKilledCycles leftRetract twiceComplexMap (n + 1) ⧸
      coefficientKilledBoundaries leftRetract twiceComplexMap (n + 1)) :=
  positiveKernelQuotientModule_nonflat n

/-- **The actual universe-changing exact functor has an earned positive kernel-model image.**
For every `n`, the source is the original nonzero relative kernel class and the
target is its native exact image under ModuleCat universe-zero-to-one ULift.
No target image nonzero is asserted.

Source: the actual native universe-changing exact functor and original exact model map.
-/
def independentPositiveKernelImage (n : ℕ) :
    coefficientKilledCycles (leftRetract.map
        worldLift)
      ((exactCoefficientFunctor worldLift).mapShortComplex.map twiceComplexMap) (n + 1) ⧸
    coefficientKilledBoundaries (leftRetract.map
        worldLift)
      ((exactCoefficientFunctor worldLift).mapShortComplex.map twiceComplexMap) (n + 1) :=
  exactMappedKernelModelMap
    worldLift
    leftRetract twiceComplexMap (n + 1) (positiveKernelQuotientClass n)

/-- **The actual independent-world kernel-model image retains its original scalar annihilation.**
For every `n`, the native exact kernel-model map is linear over the original
integer coefficient ring, so `2` kills the actual target image of the positive source class.

Source: actual exact kernel-model linearity and the original scalar-two witness.
-/
theorem independentPositiveKernelImage_two_zero (n : ℕ) :
    (2 : ℤ) • independentPositiveKernelImage n = 0 := by
  change (2 : ℤ) • exactMappedKernelModelMap
    worldLift
    leftRetract twiceComplexMap (n + 1) (positiveKernelQuotientClass n) = 0
  rw [← map_smul, positiveKernelQuotientClass_two_zero, map_zero]

/-- **The independent-world kernel chart reads the actual raw exact image of the positive vector.**
For every `n`, its chart value is the raw exact homology image of the published
positive native homology class, with the original universe-changing exact functor.

Source: earned exact kernel-model/chart naturality and the published original positive value.
-/
theorem independentPositiveKernelImage_value (n : ℕ) :
    (coefficientHomologyKernelEquiv
        (leftRetract.map worldLift)
        ((exactCoefficientFunctor worldLift).mapShortComplex.map twiceComplexMap)
        (n + 1) (independentPositiveKernelImage n)).val =
      exactCoefficientHomologyLinearMap
        worldLift
        leftRetract originalIntegralComplex (n + 1) (positiveHomologyClass n) := by
  rw [independentPositiveKernelImage, exactMappedKernelModelMap_naturality,
    exactMappedHomologyKernelMap_val, positiveKernelQuotientClass_value]

/-- **The original target positive cycle gives the actual positive cokernel-model class.**
For every `n`, the class lies in the native target-cycle boundary/image quotient
of the actual twice complex map, without a target nonzero premise.

Source: native original target-cycle quotient and published positive boundary obstruction.
-/
def originalPositiveCokernelClass (n : ℕ) :
    coefficientCycles leftRetract originalIntegralComplex (n + 1) ⧸
      coefficientCokernelSpan leftRetract twiceComplexMap (n + 1) :=
  Submodule.Quotient.mk (positiveCycle n)

/-- **The actual identity exact cokernel-model image is the original positive target class.**
For every `n`, the native exact identity quotient map retains the actual positive
target-cycle class by the original exact identity model law.

Source: the proved actual exact identity cokernel-model law.
-/
theorem identityPositiveCokernelImage_eq (n : ℕ) :
    exactMappedCokernelModelMap (𝟭 (ModuleCat R)) leftRetract twiceComplexMap (n + 1)
      (originalPositiveCokernelClass n) = originalPositiveCokernelClass n :=
  exactMappedCokernelModelMap_id leftRetract twiceComplexMap (n + 1) _

/-- **The actual identity exact cokernel-model image is nonzero.**
For every `n`, the original positive target cycle is outside the actual target
boundary/image span, so the earned identity quotient image is nonzero.

Source: the published actual positive cokernel class and identity exact model law.
-/
theorem identityPositiveCokernelImage_nonzero (n : ℕ) :
    exactMappedCokernelModelMap (𝟭 (ModuleCat R)) leftRetract twiceComplexMap (n + 1)
      (originalPositiveCokernelClass n) ≠ 0 := by
  rw [identityPositiveCokernelImage_eq]
  exact positiveCokernelQuotientClass_nonzero n

end MathlibExtTest.ExactMappedPositiveKernelModelsZModFour
