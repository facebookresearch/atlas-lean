/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/CategoryTheory/Abelian/Injective/Resolution.lean` (Mathlib):
https://github.com/leanprover-community/mathlib4
Revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Copyright (c) 2022 Jujian Zhang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jujian Zhang, Kim Morrison
-/
module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public meta import Lean.Elab.Tactic.Omega

/-!
# An injective resolution from an exact positive cochain tail

Let `K` be an integer-indexed cochain complex in an abelian category. Its
nonnegative restriction, augmented by the cycle inclusion `Z⁰(K) → K⁰`, is
a resolution of `Z⁰(K)` whenever `K` is exact in every positive degree. If
the terms of `K` are injective, this is a native injective resolution.
There is no assumption on the negative degrees of `K`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]

private abbrev nonnegativePart (K : CochainComplex C ℤ) : CochainComplex C ℕ :=
  K.restriction ComplexShape.embeddingUpNat

private def cycleAugmentation (K : CochainComplex C ℤ) :
    (CochainComplex.single₀ C).obj (K.cycles 0) ⟶ nonnegativePart K :=
  (CochainComplex.fromSingle₀Equiv (nonnegativePart K) (K.cycles 0)).symm
    ⟨K.iCycles 0, K.iCycles_d 0 1⟩

private lemma cycleAugmentation_f_zero (K : CochainComplex C ℤ) :
    (cycleAugmentation K).f 0 = K.iCycles 0 := by
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private lemma nonnegativePart_exact_succ (K : CochainComplex C ℤ)
    (hK : ∀ i : ℤ, 0 < i → K.ExactAt i) (n : ℕ) :
    (nonnegativePart K).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  let e : (nonnegativePart K).homology (n + 1) ≅ K.homology (n + 1 : ℕ) :=
    K.restrictionHomologyIso ComplexShape.embeddingUpNat n (n + 1) (n + 2)
      (by simp) (by simp) (i' := (n : ℤ)) (j' := (n + 1 : ℕ)) (k' := (n + 2 : ℕ))
      rfl rfl rfl (by simp) (by simp [add_assoc])
  exact (hK (n + 1 : ℕ) (by omega)).isZero_homology.of_iso e

private lemma cycleAugmentation_quasiIso (K : CochainComplex C ℤ)
    (hK : ∀ i : ℤ, 0 < i → K.ExactAt i) : QuasiIso (cycleAugmentation K) := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso
          (S₂ := ShortComplex.mk (K.iCycles 0) (K.d 0 1) (K.iCycles_d 0 1)) ?_).2
          ⟨ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel 0 1 (by simp)),
            inferInstance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change 𝟙 (K.cycles 0) ≫ K.iCycles 0 =
              (cycleAugmentation K).f 0 ≫ 𝟙 (K.X 0)
            rw [cycleAugmentation_f_zero K]
            exact (Category.id_comp _).trans (Category.comp_id _).symm)
          (by
            change 𝟙 (K.X 0) ≫ K.d 0 1 =
              K.d 0 1 ≫ 𝟙 (K.X 1)
            exact (Category.id_comp _).trans (Category.comp_id _).symm)
      all_goals first | rfl | exact (nonnegativePart K).shape 0 0 (by simp)
  | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact nonnegativePart_exact_succ K hK n
      · exact CochainComplex.exactAt_succ_single_obj _ _

/-- The nonnegative tail of an integer cochain complex of injectives, exact
in every positive degree, resolves its actual degree-zero cycle object.
Negative degrees are unrestricted. -/
def injectiveResolutionOfExactPositiveDegrees (K : CochainComplex C ℤ)
    [∀ i : ℤ, Injective (K.X i)]
    (hK : ∀ i : ℤ, 0 < i → K.ExactAt i) : InjectiveResolution (K.cycles 0) where
  cocomplex := K.restriction ComplexShape.embeddingUpNat
  injective n := inferInstanceAs (Injective (K.X (n : ℤ)))
  ι := (CochainComplex.fromSingle₀Equiv
    (K.restriction ComplexShape.embeddingUpNat) (K.cycles 0)).symm
      ⟨K.iCycles 0, K.iCycles_d 0 1⟩
  quasiIso := by exact cycleAugmentation_quasiIso K hK

/-- The resolution uses the original nonnegative restriction, rather than
a newly chosen resolution. -/
@[simp]
lemma injectiveResolutionOfExactPositiveDegrees_cocomplex (K : CochainComplex C ℤ)
    [∀ i : ℤ, Injective (K.X i)]
    (hK : ∀ i : ℤ, 0 < i → K.ExactAt i) :
    (injectiveResolutionOfExactPositiveDegrees K hK).cocomplex =
      K.restriction ComplexShape.embeddingUpNat := rfl

/-- Its actual degree-zero augmentation is the cycle inclusion. -/
@[simp]
lemma injectiveResolutionOfExactPositiveDegrees_ι_f_zero (K : CochainComplex C ℤ)
    [∀ i : ℤ, Injective (K.X i)]
    (hK : ∀ i : ℤ, 0 < i → K.ExactAt i) :
    (injectiveResolutionOfExactPositiveDegrees K hK).ι.f 0 = K.iCycles 0 :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

end CochainComplex
