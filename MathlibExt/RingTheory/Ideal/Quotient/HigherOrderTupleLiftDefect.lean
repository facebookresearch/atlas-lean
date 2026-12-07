/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.Quotient.HigherOrderTupleLiftOrder
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The short-word defect of a relaxed lift

Relative to a short-word lift, a relaxed lift has defects given by the short-word replacement
sum on its direction. The defect vanishes exactly on the included shorter directions. The
quotient of the longer direction space by that kernel parametrizes the realizable defects.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Ideal.Quotient

variable {A L : Type*} [CommRing A] {I : Ideal A} {q : L → A ⧸ I} {k l : ℕ}

/-- The native word correction homomorphism with its scalar compatibility. -/
def wordCorrectionLinear (k : ℕ) (I : Ideal A) (b : L → A) :
    (L → I) →ₗ[A] ((Fin (k + 1) → L) → A) where
  __ := wordCorrectionAddHom k I b
  map_smul' r t := by
    funext w
    change wordCorrection b (r • t) w = r * wordCorrection b t w
    simp only [wordCorrection, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, Finset.mul_sum,
      mul_assoc]

/-- The linear and additive kernels impose the very same word conditions. -/
theorem wordCorrectionLinear_ker (k : ℕ) (I : Ideal A) (b : L → A) :
    (wordCorrectionLinear k I b).ker.toAddSubgroup = (wordCorrectionAddHom k I b).ker := rfl

/-- Restrict the short-word correction map to the actual longer-order direction kernel. -/
def wordOrderDefect (k l : ℕ) (I : Ideal A) (b : L → A) :
    (wordCorrectionLinear l I b).ker →ₗ[A] ((Fin (k + 1) → L) → A) :=
  (wordCorrectionLinear k I b).domRestrict _

/-- The defect component is the original replacement sum, counting every position. -/
@[simp]
theorem wordOrderDefect_apply (k l : ℕ) (I : Ideal A) (b : L → A)
    (t : (wordCorrectionLinear l I b).ker) (w : Fin (k + 1) → L) :
    wordOrderDefect k l I b t w = wordCorrection b t.1 w := rfl

/-- On the direction of a relaxed lift, the defect is its actual shorter word product. -/
theorem wordOrderDefect_of_lift (hI : I ^ 2 = ⊥) (h : k ≤ l)
    (b : WordZeroLift k I q) (c : WordZeroLift l I q) (w : Fin (k + 1) → L) :
    wordOrderDefect k l I b.1
      ((wordZeroLiftTranslation hI (wordZeroLiftOrderInclusion h b)).symm c) w =
      ∏ j, c.1 (w j) := by
  let t := (wordZeroLiftTranslation hI (wordZeroLiftOrderInclusion h b)).symm c
  have hexp := prod_sub_eq_sub_wordCorrection hI b.1 (-t.1) w
  have hprod : (∏ j, (b.1 (w j) - ((-t.1) (w j) : A))) = ∏ j, c.1 (w j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [Pi.neg_apply, Submodule.coe_neg, wordZeroLiftTranslation_symm_apply,
      wordZeroLiftOrderInclusion_apply, sub_neg_eq_add]
    abel
  have hneg : wordCorrection b.1 (-t.1) w = -wordCorrection b.1 t.1 w :=
    congrFun (map_neg (wordCorrectionAddHom k I b.1) t.1) w
  rw [hprod, b.2.2 w, hneg, zero_sub, neg_neg] at hexp
  exact hexp.symm

/-- The zero-defect directions are exactly the image of the genuine short-to-long inclusion. -/
theorem wordOrderDefect_ker (hI : I ^ 2 = ⊥) (h : k ≤ l) (b : WordZeroLift k I q) :
    (wordOrderDefect k l I b.1).ker.toAddSubgroup =
      (wordZeroDirectionOrderInclusion hI h b).range := by
  ext t
  change wordCorrectionAddHom k I b.1 t.1 = 0 ↔
    ∃ s : (wordCorrectionAddHom k I b.1).ker,
      wordZeroDirectionOrderInclusion hI h b s = t
  constructor
  · intro ht
    exact ⟨⟨t.1, ht⟩, Subtype.ext rfl⟩
  · rintro ⟨s, hs⟩
    have he : s.1 = t.1 := congrArg
      (fun v : (wordCorrectionAddHom l I b.1).ker ↦ v.1) hs
    exact he ▸ s.2

/-- The native quotient by the zero-defect directions is the range of realizable defects. -/
def wordOrderDefectQuotientEquiv (k l : ℕ) (I : Ideal A) (b : L → A) :
    ((wordCorrectionLinear l I b).ker ⧸ (wordOrderDefect k l I b).ker) ≃ₗ[A]
      (wordOrderDefect k l I b).range :=
  (wordOrderDefect k l I b).quotKerEquivRange

end Ideal.Quotient
