/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutBaer
public import MathlibExtTest.Algebra.Category.CommAlgCat.SquareZeroZModFourBaerGroup
public import MathlibExtTest.Algebra.Category.CommAlgCat.SquareZeroZModNineBaerInverse

/-!
# Coefficient pushouts of nonsplit finite square-zero extensions

The zero coefficient map sends the nonzero class of ℤ/4 → ℤ/2 to the split
class, and kills the original kernel element two in the actual quotient
algebra. Identity coefficient pushout retains the class and the nonzero
kernel image, whose frame is one.

On the coefficient ℤ/3, multiplication by two is nonidentity and equals
negation. Its pushout of ℤ/9 → ℤ/3 has the negative framing and differs from
the original class. The actual canonical kernel images have frames two
after one pushout and one after two successive pushouts.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CommAlgCat CommAlgCat.FramedSquareZeroExtension

namespace MathlibExtTest.SquareZeroCoefficientPushoutValues

namespace Four

abbrev S := SquareZeroZModFour.S
abbrev M := SquareZeroZModFour.M
abbrev e := SquareZeroZModFour.extension
abbrev two := SquareZeroZModFour.two
abbrev originalClass := SquareZeroZModFourBaerGroup.nonsplitClass
abbrev zeroCoefficient : M.carrier →ₗ[↥S] M.carrier := 0
abbrev identityCoefficient : M.carrier →ₗ[↥S] M.carrier := LinearMap.id
abbrev zeroPushout := e.pushout zeroCoefficient
abbrev identityPushout := e.pushout identityCoefficient

/-- The zero coefficient map splits an actual nonzero extension class. -/
theorem zero_splits_nonzero_class : originalClass ≠ 0 ∧
    exalcommPushout zeroCoefficient originalClass = 0 :=
  ⟨SquareZeroZModFourBaerGroup.nonsplitClass_ne_zero,
    exalcommPushout_zeroCoefficient originalClass⟩

/-- The actual zero coefficient pushout representative is framed equivalent to split. -/
theorem zero_representative_equiv_split : zeroPushout.Equiv (split S M) := by
  apply (exalcomm_mk_eq_zero_iff_equiv_split S M zeroPushout).mp
  have h : exalcommPushout (S := S) (M := M) (N := M) zeroCoefficient
      (Quotient.mk' e : Exalcomm S M) = 0 :=
    exalcommPushout_zeroCoefficient (S := S) (M := M) (N := M)
      (Quotient.mk' e : Exalcomm S M)
  exact (exalcommPushout_mk (S := S) (M := M) (N := M) zeroCoefficient e).symm.trans h

def zeroKernel : ↥zeroPushout.ker := (e.pushoutRelativeHom zeroCoefficient).kernelMap two
def identityKernel : ↥identityPushout.ker :=
  (e.pushoutRelativeHom identityCoefficient).kernelMap two

private theorem zeroKernel_frame : zeroPushout.kerIso zeroKernel = (0 : ZMod 2) := by
  have h := (e.pushoutRelativeHom zeroCoefficient).kernelMap_frame two
  simpa only [zeroKernel, zeroCoefficient, LinearMap.zero_apply] using h

private theorem identityKernel_frame : identityPushout.kerIso identityKernel = (1 : ZMod 2) := by
  have h : identityPushout.kerIso identityKernel = e.kerIso two :=
    (e.pushoutRelativeHom identityCoefficient).kernelMap_frame two
  exact h.trans SquareZeroZModFour.frame_two

/-- The actual canonical algebra map for zero coefficients kills the kernel element two. -/
theorem zero_map_kills_two : (e.pushoutRelativeHom zeroCoefficient).hom two.val = 0 := by
  have hk : zeroKernel = 0 :=
    zeroPushout.kerIso.injective (zeroKernel_frame.trans zeroPushout.kerIso.map_zero.symm)
  have hv : ((e.pushoutRelativeHom zeroCoefficient).kernelMap two :
      ↥(e.pushout zeroCoefficient).E) = 0 :=
    congrArg (fun x : ↥(e.pushout zeroCoefficient).ker =>
      (x : ↥(e.pushout zeroCoefficient).E)) hk
  exact ((e.pushoutRelativeHom zeroCoefficient).kernelMap_val two).symm.trans hv

/-- Identity pushout retains the nonzero kernel image and its frame one. -/
theorem identity_map_retains_two : identityPushout.kerIso identityKernel = (1 : ZMod 2) ∧
    (e.pushoutRelativeHom identityCoefficient).hom two.val ≠ 0 := by
  refine ⟨identityKernel_frame, ?_⟩
  intro h
  have hv : ((e.pushoutRelativeHom identityCoefficient).kernelMap two :
      ↥(e.pushout identityCoefficient).E) = 0 :=
    ((e.pushoutRelativeHom identityCoefficient).kernelMap_val two).trans h
  have hk : identityKernel = 0 := Subtype.ext hv
  have hf := identityKernel_frame
  rw [hk, identityPushout.kerIso.map_zero] at hf
  exact (by decide : (0 : ZMod 2) ≠ 1) hf

/-- The identity coefficient map retains the original nonzero Baer class. -/
theorem identity_retains_nonzero_class :
    exalcommPushout identityCoefficient originalClass = originalClass ∧
      exalcommPushout identityCoefficient originalClass ≠ 0 := by
  have h := exalcommPushout_id originalClass
  exact ⟨h, fun hz => SquareZeroZModFourBaerGroup.nonsplitClass_ne_zero (h.symm.trans hz)⟩

end Four

namespace Nine

abbrev S : CommAlgCat ℤ := CommAlgCat.of ℤ (ZMod 3)
abbrev M : ModuleCat (ZMod 3) := ModuleCat.of (ZMod 3) (ZMod 3)

-- The published witness has private helpers; its public theorem identifies the same representative.
def representativeOfFramingWitness {e : FramedSquareZeroExtension S M}
    (_ : ¬ e.neg.Equiv e) : FramedSquareZeroExtension S M := e

abbrev e : FramedSquareZeroExtension S M :=
  representativeOfFramingWitness SquareZeroZModNineBaerInverse.no_neg_framed_equiv

def three : ↥e.ker :=
  ⟨(3 : ZMod 9), by
    change (ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3)) (3 : ZMod 9) = 0
    decide⟩

private theorem frame_three : e.kerIso three = (1 : ZMod 3) :=
  SquareZeroZModNineBaerInverse.frame_three

abbrev originalClass : Exalcomm S M := Quotient.mk' e
def doubleCoefficient : M.carrier →ₗ[↥S] M.carrier := (2 : ↥S) • LinearMap.id
abbrev negativeEquiv : M.carrier ≃ₗ[↥S] M.carrier := LinearEquiv.neg ↥S
abbrev firstPushout := e.pushout doubleCoefficient
abbrev secondPushout := firstPushout.pushout doubleCoefficient

private theorem double_one : doubleCoefficient (1 : ZMod 3) = (2 : ZMod 3) := by decide
private theorem double_two : doubleCoefficient (2 : ZMod 3) = (1 : ZMod 3) := by decide

theorem double_eq_negative : doubleCoefficient = negativeEquiv.toLinearMap := by
  apply LinearMap.ext
  intro x
  change (2 : ZMod 3) * x = -x
  exact (by decide : ∀ x : ZMod 3, (2 : ZMod 3) * x = -x) x

private theorem double_squared : doubleCoefficient.comp doubleCoefficient =
    (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) := by
  apply LinearMap.ext
  intro x
  change (2 : ZMod 3) * ((2 : ZMod 3) * x) = x
  rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]

/-- Multiplication by two is a nonidentity coefficient map whose square is identity. -/
theorem coefficient_double_detected : doubleCoefficient ≠
      (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) ∧
    doubleCoefficient.comp doubleCoefficient = LinearMap.id := by
  refine ⟨?_, double_squared⟩
  intro h
  have hv := LinearMap.congr_fun h (1 : ZMod 3)
  rw [double_one, LinearMap.id_apply] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

def firstKernel : ↥firstPushout.ker :=
  (e.pushoutRelativeHom doubleCoefficient).kernelMap three
def secondKernel : ↥secondPushout.ker :=
  (firstPushout.pushoutRelativeHom doubleCoefficient).kernelMap firstKernel

private theorem firstKernel_frame : firstPushout.kerIso firstKernel = (2 : ZMod 3) := by
  have h := (e.pushoutRelativeHom doubleCoefficient).kernelMap_frame three
  rw [frame_three] at h
  exact h.trans double_one

private theorem secondKernel_frame : secondPushout.kerIso secondKernel = (1 : ZMod 3) := by
  have h := (firstPushout.pushoutRelativeHom doubleCoefficient).kernelMap_frame firstKernel
  rw [firstKernel_frame] at h
  exact h.trans double_two

/-- The actual two canonical quotient maps carry the kernel frame through two and then one. -/
theorem canonical_kernel_values : firstPushout.kerIso firstKernel = (2 : ZMod 3) ∧
    secondPushout.kerIso secondKernel = (1 : ZMod 3) :=
  ⟨firstKernel_frame, secondKernel_frame⟩

def comparisonToNegative : Hom firstPushout e.neg := by
  change Hom (e.pushout doubleCoefficient) (e.reframe negativeEquiv)
  rw [double_eq_negative]
  exact pushoutReframeHom e negativeEquiv

/-- The actual coefficient pushout is the negative framing of this nonsplit representative. -/
theorem double_representative_equiv_negative : firstPushout.Equiv e.neg :=
  comparisonToNegative.equiv

private theorem double_class_eq_negative : exalcommPushout doubleCoefficient originalClass =
    -originalClass := by
  change exalcommPushout doubleCoefficient (Quotient.mk' e) =
    -(Quotient.mk' e : Exalcomm S M)
  rw [exalcommPushout_mk, exalcomm_neg_mk]
  exact Quotient.sound comparisonToNegative.equiv

/-- Multiplication by two acts as inversion and differs from identity on the actual Baer class. -/
theorem double_class_distinct : exalcommPushout doubleCoefficient originalClass = -originalClass ∧
    exalcommPushout doubleCoefficient originalClass ≠ originalClass := by
  refine ⟨double_class_eq_negative, ?_⟩
  rw [double_class_eq_negative]
  exact SquareZeroZModNineBaerInverse.baer_inverse_ne_self

/-- Two successive nonidentity coefficient pushouts return the original extension class. -/
theorem two_pushouts_return_original :
    exalcommPushout doubleCoefficient (exalcommPushout doubleCoefficient originalClass) =
      originalClass := by
  rw [exalcommPushout_comp, double_squared, exalcommPushout_id]

/-- The actual two-step representative is also framed equivalent to the original extension. -/
theorem two_representatives_return_original : secondPushout.Equiv e := by
  have h : Hom secondPushout (e.pushout (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)) := by
    change Hom ((e.pushout doubleCoefficient).pushout doubleCoefficient)
      (e.pushout (LinearMap.id : M.carrier →ₗ[↥S] M.carrier))
    have hc : Hom ((e.pushout doubleCoefficient).pushout doubleCoefficient)
        (e.pushout (doubleCoefficient.comp doubleCoefficient)) :=
      pushoutCompositionHom e doubleCoefficient doubleCoefficient
    rw [double_squared] at hc
    exact hc
  exact (h.comp (pushoutIdentityHom e)).equiv

end Nine

end MathlibExtTest.SquareZeroCoefficientPushoutValues
