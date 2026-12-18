/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientScalarCriteria
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyEndObstruction
public import MathlibExtTest.CategoryTheory.Abelian.CoefficientHomologyPositiveIntegralZModFour

/-!
# Actual positive integral kernel and cokernel quotient classes

The original twice-identity complex map is nonzero on the published ZMod-four
coefficient complex, while its entire native homology map is zero. The actual
positive cycle therefore gives nonzero kernel and cokernel quotient classes.
Its original scalar-two annihilation proves intrinsic nonflatness of the kernel
relative quotient. No target class or nonzero output is supplied as a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
open MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceKernelZModFourBoundary
open MathlibExtTest.CoefficientObstructionIntegralZModFour
open MathlibExtTest.CoefficientHomologyPositiveIntegralZModFour

namespace MathlibExtTest.MappedCoefficientPositiveKernelCokernelZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual original coefficient complex has its nonzero twice-identity endomorphism.**
For the published integral ZMod-four complex, the original three-component map is
\(2\,\mathrm{id}\), given by native addition of the two actual complex identities.

Source: the published original integral coefficient complex and native preadditive identity maps.
-/
def twiceComplexMap : originalIntegralComplex ⟶ originalIntegralComplex :=
  𝟙 originalIntegralComplex + 𝟙 originalIntegralComplex

/-- **The actual original twice complex map retains the nonzero integral middle diagram map.**
Its middle component is the published `integralTwice`, with its original nonzero
regular ZMod-four component; the native homology output is not used.

Source: actual original complex addition and the published integral twice map.
-/
theorem twiceComplexMap_middle : twiceComplexMap.τ₂ = integralTwice := rfl

/-- **The actual original twice coefficient complex morphism is nonzero.**
Its original middle coefficient diagram map is the published nonzero integral twice map.

Source: actual original middle-component projection and the published nonzero witness.
-/
theorem twiceComplexMap_nonzero : twiceComplexMap ≠ 0 := by
  intro h
  apply integralTwice_ne_zero
  have hm := congrArg (fun f : originalIntegralComplex ⟶ originalIntegralComplex => f.τ₂) h
  rwa [twiceComplexMap_middle] at hm

/-- **The actual original twice map is zero on the full native positive cycle module.**
For every `n`, its cycle-map middle vector is the published whole zero quotient map
of `integralTwice`, so every actual original cycle maps to zero.

Source: actual cycle-map middle coordinates and the published integral quotient zero theorem.
-/
theorem twiceCycleMap_zero (n : ℕ) :
    coefficientCycleMap leftRetract twiceComplexMap (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [coefficientCycleMap_apply_val, twiceComplexMap_middle]
  change (coefficientMap leftRetract integralTwice (n + 1)).hom z.val = 0
  rw [integralTwice_quotient_zero] <;> rfl

/-- **The actual nonzero original twice complex map has zero native positive homology map.**
For every `n`, all original cycle images are zero and hence actual boundaries;
the native arbitrary-map class criterion gives the whole zero homology map.

Source: earned actual cycle-map zero and the original cycle-boundary map-zero criterion.
-/
theorem twiceHomologyMap_zero (n : ℕ) :
    (coefficientHomologyFunctor leftRetract (n + 1)).map twiceComplexMap = 0 := by
  apply (coefficientHomologyMap_zero_iff leftRetract twiceComplexMap (n + 1)).mpr
  intro z
  rw [twiceCycleMap_zero]
  exact (coefficientBoundaries leftRetract originalIntegralComplex (n + 1)).zero_mem

/-- **The actual positive source cycle belongs to the killed-cycle preimage.**
For every `n`, the published positive cycle is in `Z_0(twiceComplexMap)` because
its actual whole cycle map is zero and thus lands in the original target boundary module.

Source: the actual original cycle-map zero identity and published positive source cycle.
-/
def positiveKilledCycle (n : ℕ) : coefficientKilledCycles leftRetract twiceComplexMap (n + 1) :=
  ⟨positiveCycle n, by
    change (coefficientCycleMap leftRetract twiceComplexMap (n + 1)).hom (positiveCycle n) ∈ _
    rw [twiceCycleMap_zero]
    exact (coefficientBoundaries leftRetract originalIntegralComplex (n + 1)).zero_mem⟩

/-- **The actual positive killed cycle gives its original relative kernel quotient class.**
For every `n`, the class is `[positiveKilledCycle n]` in the actual original quotient
`Z_0(twiceComplexMap)/B_0(twiceComplexMap)`.

Source: the earned original killed-cycle preimage and native relative boundary quotient.
-/
def positiveKernelQuotientClass (n : ℕ) :
    coefficientKilledCycles leftRetract twiceComplexMap (n + 1) ⧸
      coefficientKilledBoundaries leftRetract twiceComplexMap (n + 1) :=
  Submodule.Quotient.mk (positiveKilledCycle n)

/-- **The actual kernel chart reads the original positive native homology vector.**
For every `n`, the earned kernel equivalence sends the original quotient class to
the native kernel vector whose underlying value is `positiveHomologyClass n`.

Source: actual kernel-equivalence representatives and the published positive class map.
-/
theorem positiveKernelQuotientClass_value (n : ℕ) :
    (coefficientHomologyKernelEquiv leftRetract twiceComplexMap (n + 1)
      (positiveKernelQuotientClass n)).val = positiveHomologyClass n := by
  rw [positiveKernelQuotientClass, coefficientHomologyKernelEquiv_mk] <;> rfl

/-- **The actual positive kernel relative quotient class is nonzero.**
For every `n`, its earned kernel-chart value is the published nonzero native
positive homology class, so the original relative quotient class cannot vanish.

Source: actual original kernel chart and published positive nonzero homology vector.
-/
theorem positiveKernelQuotientClass_nonzero (n : ℕ) : positiveKernelQuotientClass n ≠ 0 := by
  intro h
  have hv := congrArg (fun z => (coefficientHomologyKernelEquiv leftRetract
    twiceComplexMap (n + 1) z).val) h
  rw [positiveKernelQuotientClass_value, map_zero] at hv
  exact positiveHomologyClass_ne_zero n hv

/-- **The original positive killed-cycle vector is killed by the actual integer scalar two.**
For every `n`, its underlying original quotient vector is the published scalar-two
positive class; both relative subtype inclusions retain that original action.

Source: the published actual positive integral quotient scalar identity.
-/
theorem positiveKilledCycle_two_zero (n : ℕ) : (2 : ℤ) • positiveKilledCycle n = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact positiveClass_two_smul_zero n

/-- **The actual positive relative kernel quotient class is killed by integer two.**
For every `n`, native module quotient projection carries the original scalar-two
killed-cycle identity to the actual relative quotient class.

Source: native linear quotient projection on the actual original scalar witness.
-/
theorem positiveKernelQuotientClass_two_zero (n : ℕ) :
    (2 : ℤ) • positiveKernelQuotientClass n = 0 := by
  change (2 : ℤ) • (coefficientKilledBoundaries leftRetract twiceComplexMap (n + 1)).mkQ
    (positiveKilledCycle n) = 0
  rw [← (coefficientKilledBoundaries leftRetract twiceComplexMap (n + 1)).mkQ.map_smul
    (2 : ℤ) (positiveKilledCycle n), positiveKilledCycle_two_zero, map_zero]

/-- **The actual relative kernel quotient module is intrinsically nonflat over the integers.**
For every `n`, its original nonzero class is killed by the regular scalar `2`,
contradicting native regular-scalar injectivity if the actual module were flat.

Source: earned positive relative class and native flat-module scalar injectivity.
-/
theorem positiveKernelQuotientModule_nonflat (n : ℕ) :
    ¬ Module.Flat ℤ (coefficientKilledCycles leftRetract twiceComplexMap (n + 1) ⧸
      coefficientKilledBoundaries leftRetract twiceComplexMap (n + 1)) := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := coefficientKilledCycles leftRetract twiceComplexMap (n + 1) ⧸
      coefficientKilledBoundaries leftRetract twiceComplexMap (n + 1)) hr
  change Function.Injective (fun z : coefficientKilledCycles leftRetract twiceComplexMap (n + 1) ⧸
    coefficientKilledBoundaries leftRetract twiceComplexMap (n + 1) => (2 : ℤ) • z) at hi
  exact positiveKernelQuotientClass_nonzero n
    (hi ((positiveKernelQuotientClass_two_zero n).trans (smul_zero (2 : ℤ)).symm))

/-- **The actual original twice-map cokernel span is exactly the original target boundary module.**
For every `n`, the actual cycle map is zero, so its native cycle range contributes
nothing to `B(T)+range Z(twiceComplexMap)`.

Source: earned whole cycle-map zero and native linear-map zero range.
-/
theorem twiceCokernelSpan_boundary (n : ℕ) :
    coefficientCokernelSpan leftRetract twiceComplexMap (n + 1) =
      coefficientBoundaries leftRetract originalIntegralComplex (n + 1) := by
  rw [coefficientCokernelSpan, twiceCycleMap_zero]
  change _ ⊔ (0 : coefficientCycles leftRetract originalIntegralComplex (n + 1) →ₗ[ℤ]
    coefficientCycles leftRetract originalIntegralComplex (n + 1)).range = _
  rw [LinearMap.range_zero, sup_bot_eq]

/-- **The actual positive target cycle gives a nonzero cokernel cycle-quotient class.**
For every `n`, its quotient is by the actual target boundary/image span, which
equals the original boundary module. The published positive cycle is outside that module.

Source: the actual original cokernel span and published positive boundary obstruction.
-/
theorem positiveCokernelQuotientClass_nonzero (n : ℕ) :
    (Submodule.Quotient.mk (positiveCycle n) : coefficientCycles leftRetract
      originalIntegralComplex (n + 1) ⧸ coefficientCokernelSpan leftRetract twiceComplexMap
      (n + 1)) ≠ 0 := by
  intro h
  have hb := Submodule.Quotient.mk_eq_zero.mp h
  rw [twiceCokernelSpan_boundary] at hb
  exact positiveCycle_not_boundary n hb

end MathlibExtTest.MappedCoefficientPositiveKernelCokernelZModFour
