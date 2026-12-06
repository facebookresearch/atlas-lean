/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraEqualizerTranslation

/-!
# Consumer tests for the equalizer of translation and identity

Evaluation at zero detects the displacement of the variable before reduction. Its
residue class belongs to the reduced equalizer, but has no lift in the original one.
-/

noncomputable section

open CategoryTheory Limits Polynomial CommAlgCat CommAlgCat.DualNumberTranslation

private abbrev D := DualNumber ℤ
private abbrev P := Polynomial D
private abbrev A := CommAlgCat.of ℤ P
private abbrev eps : D := DualNumber.eps

example : (translation (X : P)).eval 0 = eps ∧ (translation (X : P)).eval 0 ≠ 0 := by
  have h : (translation (X : P)).eval 0 = eps := by rw [translation_X]; simp
  refine ⟨h, ?_⟩
  intro hz
  exact one_ne_zero (congrArg TrivSqZeroExt.snd (h.symm.trans hz))

example : (translation.symm (X : P)).eval 0 = -eps := by
  rw [translation_symm_X]
  simp

example : translation.symm.toAlgHom.comp translation.toAlgHom = AlgHom.id ℤ P := by
  apply AlgHom.ext
  intro p
  exact translation.symm_apply_apply p

example : translation.toAlgHom.comp translation.symm.toAlgHom = AlgHom.id ℤ P := by
  apply AlgHom.ext
  intro p
  exact translation.apply_symm_apply p

example : translation (3 * (X : P) + C eps) = 3 * X + 4 * C eps := by
  rw [map_add, map_mul, map_ofNat, translation_X]
  have h : translation (C eps) = C eps := taylor_C _ _
  rw [h]
  ring

example : reductionMap translationHom (Ideal.Quotient.mk (nilradical P) (X : P)) =
    variableClass.val := by
  change reductionMap translationHom (Ideal.Quotient.mk (nilradical P) (X : P)) =
    Ideal.Quotient.mk (nilradical P) (X : P)
  rw [reductionMap_translationHom]
  rfl

example : variableClass.val ≠ 0 := by
  intro h
  change Ideal.Quotient.mk (nilradical P) (X : P) = 0 at h
  have hn := (Polynomial.isNilpotent_iff.mp
    (mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))) 1
  rw [coeff_X_one] at hn
  exact not_isNilpotent_one hn

example (p : (reductionFunctor ℤ).obj (CommAlgCat.of ℤ
    (AlgHom.equalizer translationHom.hom (Hom.hom (𝟙 A))))) :
    (reductionEqualizerComparison translationHom (𝟙 A) p).val ≠
      Ideal.Quotient.mk (nilradical P) (X : P) := by
  intro h
  exact variableClass_not_mem_range ⟨p, Subtype.ext h⟩

example : ¬ PreservesLimit (parallelPair translationHom (𝟙 A)) (reductionFunctor ℤ) :=
  not_preservesLimit_dualNumberTranslation
