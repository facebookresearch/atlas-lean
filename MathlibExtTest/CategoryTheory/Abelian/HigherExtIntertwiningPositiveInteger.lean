/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningTransformations
public import MathlibExtTest.CategoryTheory.Abelian.TwoStageHigherExtPositiveInteger

/-!
# Genuine nonflat integer classes under checked coefficient source maps

The original integer source has a nonzero twice-identity endomorphism. It
intertwines every actual coefficient representation by native distributivity,
so the checked source precomposition is an actual module morphism. It kills
the published nonzero positive integer Ext class and its nonzero first-arrow
image. The restricted positive Ext module is genuinely nonflat, witnessed by
the original nonzero class killed by integer two.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext.SourceEnd
open MathlibExtTest.TwoStageHigherExtPositiveInteger

namespace MathlibExtTest.HigherExtIntertwiningPositiveInteger

local instance : HasExt.{0} (ModuleCat.{0} ℤ) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual integer coefficient source has its original twice-identity map.**
The source object is the published `integerSource=ModuleCat.of ℤ ℤ`, and the
original morphism is the sum of its two native identities.

Source: actual published integer source and native preadditive identity addition.
-/
def integerTwice : integerSource ⟶ integerSource := 𝟙 integerSource + 𝟙 integerSource

/-- **The actual integer twice-identity morphism is nonzero.**
Its original value at the integer unit is `1+1=2`, which is nonzero in ℤ.

Source: actual native integer identity values and integer arithmetic.
-/
theorem integerTwice_nonzero : integerTwice ≠ 0 := by
  intro hz
  have h := congrArg (fun f : integerSource ⟶ integerSource => f.hom 1) hz
  change (1 : ℤ) + 1 = 0 at h
  exact (show (1 : ℤ) + 1 ≠ 0 by decide) h

/-- **The original integer coefficient representation is the native integer cast into the source End
ring.**
The representation is `Int.castRingHom ((End integerSource)ᵐᵒᵖ)`, with the
canonical opposite source-End module action reused through native scalar restriction.

Source: native integer ring map into the actual opposite source-End ring.
-/
def integerCoefficient : ℤ →+* (End integerSource)ᵐᵒᵖ := Int.castRingHom _

/-- **The actual twice-identity map intertwines the original integer coefficient representation.**
Every represented End morphism commutes with two native identities by actual
preadditive distributivity; no linearity axiom is supplied.

Source: original coefficient End morphisms and native composition/addition identities.
-/
theorem integerTwice_intertwining :
    ∀ z : ℤ, (integerCoefficient z).unop.asHom ≫ integerTwice =
      integerTwice ≫ (integerCoefficient z).unop.asHom := by
  intro z
  simp only [integerTwice, Preadditive.comp_add, Preadditive.add_comp,
    Category.comp_id, Category.id_comp]

/-- **The actual integer-restricted SourceEnd module retains the positive native Ext class.**
For every `k`, its target is the actual first module of `integerSequence k`,
and the vector is the published degree-zero positive integer coefficient Ext class.

Source: native scalar restriction of canonical SourceEnd modules and actual positive integer Ext.
-/
def restrictedPositiveClass (k : ℕ) :
    (ModuleCat.restrictScalars integerCoefficient).obj
      (object integerSource 0 (integerSequence k).X₁) :=
  positiveIntegerExtClass k

/-- **The actual restricted positive integer Ext class is nonzero.**
For every `k`, native scalar restriction retains the original additive vector,
which is the published nonzero positive integer Ext class.

Source: actual positive integer Ext nonzero and native scalar restriction.
-/
theorem restrictedPositiveClass_nonzero (k : ℕ) : restrictedPositiveClass k ≠ 0 :=
  positiveIntegerExtClass_nonzero k

/-- **The checked nonzero source morphism kills the actual nonzero positive Ext class.**
For every `k`, native precomposition by the original twice identity doubles
the actual degree-zero class, whose original integer-two action is zero.

Source: checked source coefficient refinement, native Ext addition/unit, and positive scalar
witness.
-/
theorem integerTwice_precomposition_positive_zero (k : ℕ) :
    (coefficientPrecomposition integerCoefficient integerCoefficient integerTwice
      integerTwice_intertwining (integerSequence k).X₁ 0).hom (restrictedPositiveClass k) = 0 := by
  have hα : positiveIntegerExtClass k + positiveIntegerExtClass k = 0 := by
    simpa only [two_smul ℤ] using positiveIntegerExtClass_two_smul_zero k
  change (Ext.mk₀ integerTwice).comp (positiveIntegerExtClass k) (zero_add 0) = 0
  rw [integerTwice, Ext.mk₀_add, Ext.add_comp, Ext.mk₀_id_comp, Ext.mk₀_id_comp]
  exact hα

/-- **The actual checked integer coefficient source map is not injective on native Ext classes.**
For every `k`, the constructed coefficient-linear morphism kills the original
nonzero positive class; no source faithfulness or flatness is assumed.

Source: actual positive source-map annihilation and positive restricted Ext nonzero.
-/
theorem integerTwice_precomposition_not_injective (k : ℕ) :
    ¬ Function.Injective (coefficientPrecomposition integerCoefficient integerCoefficient
      integerTwice
      integerTwice_intertwining (integerSequence k).X₁ 0).hom := by
  intro hi
  have hz : restrictedPositiveClass k = 0 := hi
    ((integerTwice_precomposition_positive_zero k).trans
      (map_zero (coefficientPrecomposition integerCoefficient integerCoefficient integerTwice
        integerTwice_intertwining (integerSequence k).X₁ 0).hom).symm)
  exact restrictedPositiveClass_nonzero k hz

/-- **The actual positive first-arrow image is retained as a nonzero integer coefficient Ext
vector.**
For every `k`, its original native degree-zero value is the image of the
published positive integer class under the actual monic first sequence arrow.

Source: published nonzero positive first-arrow Ext image and native scalar restriction.
-/
def restrictedPositiveFirstClass (k : ℕ) :
    (ModuleCat.restrictScalars integerCoefficient).obj
      (object integerSource 0 (integerSequence k).X₂) :=
  (positiveIntegerExtClass k).comp (Ext.mk₀ (integerSequence k).f) (add_zero 0)

/-- **The actual restricted positive first-arrow class is nonzero.**
For every `k`, its original native first-arrow Ext image remains the published
nonzero coefficient vector under integer scalar restriction.

Source: actual positive first-arrow nonzero and native scalar restriction.
-/
theorem restrictedPositiveFirstClass_nonzero (k : ℕ) : restrictedPositiveFirstClass k ≠ 0 :=
  positiveIntegerExtClass_first_nonzero k

/-- **The checked source map kills the actual nonzero first-arrow coefficient class.**
For every `k`, native target naturality retains the actual first-arrow image,
and its source is the original positive class killed by the checked twice source map.

Source: checked coefficient source target naturality and actual positive annihilation.
-/
theorem integerTwice_precomposition_first_zero (k : ℕ) :
    (coefficientPrecomposition integerCoefficient integerCoefficient integerTwice
      integerTwice_intertwining (integerSequence k).X₂ 0).hom
        (restrictedPositiveFirstClass k) = 0 := by
  have h := coefficientPrecomposition_target_naturality integerCoefficient integerCoefficient
    integerTwice integerTwice_intertwining (integerSequence k).X₁ 0 (integerSequence k).f
  have hv := congrArg (fun f :
    (ModuleCat.restrictScalars integerCoefficient).obj
        (object integerSource 0 (integerSequence k).X₁) ⟶
      (ModuleCat.restrictScalars integerCoefficient).obj
        (object integerSource 0 (integerSequence k).X₂) => f.hom (restrictedPositiveClass k)) h
  change (coefficientPrecomposition integerCoefficient integerCoefficient integerTwice
    integerTwice_intertwining (integerSequence k).X₂ 0).hom
      (restrictedPositiveFirstClass k) = _ at hv
  rw [integerTwice_precomposition_positive_zero, map_zero] at hv
  exact hv

/-- **Integer two kills the actual nonzero restricted positive Ext class.**
For every `k`, the restricted integer action is a genuine module action, so
twice its original positive vector is the same zero additive double.

Source: actual positive integer Ext doubled value and native integer module scalar addition.
-/
theorem restrictedPositiveClass_two_smul_zero (k : ℕ) :
    (2 : ℤ) • restrictedPositiveClass k = 0 := by
  have hα : restrictedPositiveClass k + restrictedPositiveClass k = 0 := by
    simpa only [two_smul ℤ] using positiveIntegerExtClass_two_smul_zero k
  simpa only [two_smul ℤ] using hα

/-- **The actual restricted positive integer coefficient Ext module is genuinely nonflat.**
For every `k`, its original nonzero positive vector is killed by the regular
integer scalar two, contradicting native scalar injectivity for flat integer modules.

Source: actual nonzero restricted Ext scalar witness and native flat-module theorem.
-/
theorem restrictedPositiveExtModule_nonflat (k : ℕ) :
    ¬ Module.Flat ℤ ((ModuleCat.restrictScalars integerCoefficient).obj
      (object integerSource 0 (integerSequence k).X₁)) := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := (ModuleCat.restrictScalars integerCoefficient).obj
      (object integerSource 0 (integerSequence k).X₁)) hr
  change Function.Injective (fun α : (ModuleCat.restrictScalars integerCoefficient).obj
    (object integerSource 0 (integerSequence k).X₁) => (2 : ℤ) • α) at hi
  exact restrictedPositiveClass_nonzero k
    (hi ((restrictedPositiveClass_two_smul_zero k).trans (smul_zero (2 : ℤ)).symm))

end MathlibExtTest.HigherExtIntertwiningPositiveInteger
