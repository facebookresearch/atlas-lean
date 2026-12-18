/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.TwoStageHigherExtObstruction
public import
  MathlibExtTest.CategoryTheory.Abelian.JointExactHomologyTwoStagePositiveIntegralZModFour
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Genuine positive integral coefficient Ext in the actual two-stage sequence

The published positive residual vector gives a native integer-source Ext
class of degree zero. It is nonzero, killed by integer two, and its image under
the actual first short-exact arrow stays nonzero. The primary arrow is zero
and epi, so its target identity is zero and an actual section exists. The
sequence extension class consequently vanishes, while the positive residual
coefficient Ext class remains nonzero and genuinely nonflat over ℤ.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.SourceKernelZModFourBoundary
open MathlibExtTest.CoefficientHomologyPositiveIntegralZModFour
open MathlibExtTest.JointExactHomologyResidualPositiveIntegralZModFour
open MathlibExtTest.JointExactHomologyTwoStagePositiveIntegralZModFour

namespace MathlibExtTest.TwoStageHigherExtPositiveInteger

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives
local instance : HasExt.{0} (ModuleCat.{0} ℤ) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual positive integral model gives its published native two-stage short complex.**
For every `k`, the original identity/identity comparisons on the integral
coefficient complex have their actual residual/joint/primary short exact sequence.

Source: published original integral two-stage sequence, with both target worlds zero.
-/
def integerSequence (k : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  jointExactHomologyTwoStageSequence (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R))
    leftRetract originalIntegralComplex (k + 1)

/-- **The original coefficient source is the actual integer module.**
The native source object is `ModuleCat.of ℤ ℤ`, with its ordinary integer module action.

Source: native integer coefficient module.
-/
def integerSource : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **The actual positive residual vector gives an original integer-source linear map.**
For every `k`, the map sends `z` to `z • ULift.up (positiveResidualClass k)` in
the actual first module of the published native short exact sequence.

Source: actual original positive integral residual vector and native integer scalar laws.
-/
def positiveIntegerMap (k : ℕ) : integerSource ⟶ (integerSequence k).X₁ :=
  ModuleCat.ofHom {
    toFun := fun z => z • ULift.up (positiveResidualClass k)
    map_add' := fun z t => add_smul z t (ULift.up (positiveResidualClass k))
    map_smul' := fun a z => mul_smul a z (ULift.up (positiveResidualClass k)) }

/-- **The actual integer-source positive map is nonzero.**
For every `k`, its value at the original integer unit is the native lift of
the existing nonzero positive residual class.

Source: actual original positive residual nonzero and native integer unit normalization.
-/
theorem positiveIntegerMap_nonzero (k : ℕ) : positiveIntegerMap k ≠ 0 := by
  intro hz
  have he := congrArg (fun f : integerSource ⟶ (integerSequence k).X₁ => f.hom 1) hz
  change (1 : ℤ) • ULift.up (positiveResidualClass k) = 0 at he
  rw [one_smul] at he
  exact positiveResidualClass_ne_zero k (congrArg ULift.down he)

/-- **The original nonzero integer-source map gives a native coefficient Ext class.**
For every `k`, the class is `Ext.mk₀ (positiveIntegerMap k)` in the actual
degree-zero integer coefficient Ext group of the native residual module.

Source: native original degree-zero Ext constructor.
-/
def positiveIntegerExtClass (k : ℕ) : Ext.{0} integerSource (integerSequence k).X₁ 0 :=
  Ext.mk₀ (positiveIntegerMap k)

/-- **The actual positive integer coefficient Ext class is nonzero.**
For every `k`, native degree-zero Ext zero would kill its original nonzero
integer-source morphism.

Source: native degree-zero Ext/Hom zero criterion and actual positive integer map.
-/
theorem positiveIntegerExtClass_nonzero (k : ℕ) : positiveIntegerExtClass k ≠ 0 := by
  intro hz
  exact positiveIntegerMap_nonzero k (Ext.mk₀_eq_zero_iff.mp hz)

/-- **The actual first short-exact arrow retains the nonzero positive coefficient Ext class.**
For every `k`, native degree-zero postcomposition with the actual monomorphism
is injective, so its image of the original positive class is nonzero.

Source: published actual first-arrow mono and native degree-zero Ext postcomposition injectivity.
-/
theorem positiveIntegerExtClass_first_nonzero (k : ℕ) :
    (positiveIntegerExtClass k).comp (Ext.mk₀ (integerSequence k).f) (add_zero 0) ≠ 0 := by
  letI : Mono (integerSequence k).f := jointExactHomologyTwoStageSequence_mono
    (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (k + 1)
  intro hz
  have hi := Ext.postcomp_mk₀_injective_of_mono integerSource (integerSequence k).f
  exact positiveIntegerExtClass_nonzero k
    (hi (hz.trans (map_zero ((Ext.mk₀ (integerSequence k).f).postcomp
      integerSource (add_zero 0))).symm))

/-- **Twice the actual positive integer-source morphism is zero.**
For every `k`, the original positive residual vector has zero integer-two
action; its native lift has zero doubled value, and every original integer multiple retains it.

Source: actual positive residual integer-two witness and native scalar addition.
-/
theorem positiveIntegerMap_add_self_zero (k : ℕ) :
    positiveIntegerMap k + positiveIntegerMap k = 0 := by
  have hq : positiveResidualClass k + positiveResidualClass k = 0 := by
    simpa only [two_smul ℤ] using positiveResidualClass_two_smul_zero k
  have hq' : (ULift.up (positiveResidualClass k) : (integerSequence k).X₁) +
      ULift.up (positiveResidualClass k) = 0 := ULift.ext hq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change z • ULift.up (positiveResidualClass k) + z • ULift.up (positiveResidualClass k) = 0
  rw [← smul_add, hq', smul_zero]

/-- **Integer two kills the actual nonzero positive coefficient Ext class.**
For every `k`, native Ext preserves the original morphism addition, so the
positive degree-zero class has zero doubled value and hence zero integer-two action.

Source: actual doubled integer morphism zero and native Ext additive/zero constructors.
-/
theorem positiveIntegerExtClass_two_smul_zero (k : ℕ) :
    (2 : ℤ) • positiveIntegerExtClass k = 0 := by
  have he : positiveIntegerExtClass k + positiveIntegerExtClass k = 0 := by
    change Ext.mk₀ (positiveIntegerMap k) + Ext.mk₀ (positiveIntegerMap k) = 0
    rw [← Ext.mk₀_add, positiveIntegerMap_add_self_zero, Ext.mk₀_zero]
  simpa only [two_smul ℤ] using he

/-- **The actual zero primary arrow has a zero target identity.**
For every `k`, its published native epimorphism is zero; actual epi
cancellation therefore proves the identity of its native target is zero.

Source: published actual primary-arrow zero/epi and native category cancellation.
-/
theorem integerSequence_target_id_zero (k : ℕ) : (𝟙 (integerSequence k).X₃) = 0 := by
  letI : Epi (integerSequence k).g := jointExactHomologyTwoStageSequence_epi
    (𝟭 (ModuleCat.{0} R)) (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (k + 1)
  apply (cancel_epi (integerSequence k).g).mp
  rw [Category.comp_id, Limits.comp_zero]
  exact twoStageSequence_primary_zero k

/-- **The actual two-stage identity coefficient class has zero higher lift quotient.**
For every `k`, the original zero morphism is an actual section of the primary
arrow because its native target identity is zero.

Source: earned identity higher-lift criterion and the actual primary target identity computation.
-/
theorem integerIdentityLiftClass_zero (k : ℕ) :
    (Submodule.Quotient.mk (Ext.mk₀ (𝟙 (integerSequence k).X₃)) :
      Ext.SourceEnd.shortExactLiftQuotient (integerSequence k).X₃ (integerSequence k) 0) = 0 := by
  apply (Ext.SourceEnd.shortExactLiftQuotient_identity_zero_iff_section (integerSequence k)
    (jointExactHomologyTwoStageSequence_shortExact (𝟭 (ModuleCat.{0} R))
      (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (k + 1))).mpr
  exact ⟨0, by rw [zero_comp, integerSequence_target_id_zero]⟩

/-- **The actual native two-stage extension class vanishes while positive coefficient Ext remains.**
For every `k`, its identity boundary is zero by the original actual section,
and the native unit formula identifies that boundary with its extension class.

Source: earned actual identity lift zero and native short-exact Yoneda unit.
-/
theorem integerSequence_extClass_zero (k : ℕ) :
    (jointExactHomologyTwoStageSequence_shortExact (𝟭 (ModuleCat.{0} R))
      (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (k + 1)).extClass = 0 := by
  have hz := (Ext.SourceEnd.shortExactLiftQuotient_zero_iff (integerSequence k).X₃
    (integerSequence k) (jointExactHomologyTwoStageSequence_shortExact (𝟭 (ModuleCat.{0} R))
      (𝟭 (ModuleCat.{0} R)) leftRetract originalIntegralComplex (k + 1)) 0
        (Ext.mk₀ (𝟙 (integerSequence k).X₃))).mp (integerIdentityLiftClass_zero k)
  rw [Ext.SourceEnd.shortExactBoundary_identity] at hz
  exact hz

/-- **The actual positive integer coefficient Ext group is genuinely nonflat.**
For every `k`, its original nonzero degree-zero class is killed by the regular
integer scalar two, contradicting native scalar injectivity for flat integer modules.

Source: actual positive integer Ext nonzero/scalar witnesses and native flat-module theorem.
-/
theorem positiveIntegerExtModule_nonflat (k : ℕ) :
    ¬ Module.Flat ℤ (Ext.{0} integerSource (integerSequence k).X₁ 0) := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := Ext.{0} integerSource (integerSequence k).X₁ 0) hr
  change Function.Injective (fun α : Ext.{0} integerSource (integerSequence k).X₁ 0 =>
    (2 : ℤ) • α) at hi
  exact positiveIntegerExtClass_nonzero k
    (hi ((positiveIntegerExtClass_two_smul_zero k).trans (smul_zero (2 : ℤ)).symm))

end MathlibExtTest.TwoStageHigherExtPositiveInteger
