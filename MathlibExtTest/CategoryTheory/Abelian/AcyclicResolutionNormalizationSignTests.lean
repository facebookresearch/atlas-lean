/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.AcyclicResolutionNormalizationSign
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Tactic.NormNum

/-!
# Scalar normalization in a preadditive category without a zero object

The native one-object category of `ULift.{2} ℤ` has its object in universe zero and
endomorphisms in universe two. Its object is not zero, so this is not an abelian-category
model. The raw endomorphism with coefficient three is formed before the normalization
isomorphism. Degree-one normalization changes it to minus three, and the actual inverse
returns the original endomorphism. The changed coordinate differs from the unsigned input.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution

namespace MathlibExtTest.AcyclicResolutionNormalizationSign

private abbrev R := ULift.{2} ℤ
private abbrev C := SingleObj R
private def X : C := SingleObj.star R

private def raw : X ⟶ X := (⟨3⟩ : R)
private def normalization : X ≅ X := acyclicResolutionNormalizationIso X 1

private lemma normalization_hom : normalization.hom = (⟨-1⟩ : R) := by
  change acyclicResolutionNormalizationSign 1 • (1 : R) = (⟨-1⟩ : R)
  rw [acyclicResolutionNormalizationSign_one]
  apply ULift.ext
  change (-1 : ℤ) • (1 : ℤ) = (-1 : ℤ)
  norm_num

private lemma normalized_raw : raw ≫ normalization.hom = (⟨-3⟩ : R) := by
  rw [SingleObj.comp_as_mul, normalization_hom]
  apply ULift.ext
  change (-1 : ℤ) * 3 = (-3 : ℤ)
  norm_num

private lemma inverse_returns_raw : (raw ≫ normalization.hom) ≫ normalization.inv = raw := by
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma object_not_zero : ¬ IsZero X := by
  intro h
  have he : (𝟙 X : X ⟶ X) = 0 := h.eq_of_src _ _
  have h10 := congrArg (fun f : R => f.down) he
  change (1 : ℤ) = 0 at h10
  exact one_ne_zero h10

example :
    raw ≫ normalization.hom = (⟨-3⟩ : R) ∧
    (raw ≫ normalization.hom) ≫ normalization.inv = raw ∧
    raw ≫ normalization.hom ≠ raw ∧ ¬ IsZero X := by
  refine ⟨normalized_raw, inverse_returns_raw, ?_, object_not_zero⟩
  intro h
  rw [normalized_raw] at h
  have h31 := congrArg (fun f : R => f.down) h
  change (-3 : ℤ) = 3 at h31
  norm_num at h31

end MathlibExtTest.AcyclicResolutionNormalizationSign
