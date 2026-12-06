/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.Quotient.HigherOrderTupleLift
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Translation in higher-order joint lift fibers

Over a square-zero ideal, a chosen lift whose words of length `k + 1` vanish identifies
its lift fiber with the additive kernel of the word correction map. The map sums over
positions, so a repeated label contributes once at each occurrence.
-/

@[expose] public section

open scoped BigOperators

namespace Ideal.Quotient

variable {A ι : Type*} [CommRing A]

/-- The joint lifts of a fixed quotient tuple on which every word of length `k + 1` vanishes. -/
abbrev WordZeroLift (k : ℕ) (I : Ideal A) (q : ι → A ⧸ I) :=
  {b : ι → A // (∀ i, mk I (b i) = q i) ∧ ∀ w : Fin (k + 1) → ι, (∏ j, b (w j)) = 0}

/-- The additive map taking a tuple of ideal directions to its changes in the word products. -/
def wordCorrectionAddHom (k : ℕ) (I : Ideal A) (b : ι → A) :
    (ι → I) →+ ((Fin (k + 1) → ι) → A) where
  toFun t w := wordCorrection b t w
  map_zero' := funext fun _ ↦ by simp [wordCorrection]
  map_add' s t := funext fun _ ↦ by
    simp only [wordCorrection, Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]

/-- The word component is the sum of the single-position replacements. -/
@[simp]
theorem wordCorrectionAddHom_apply (k : ℕ) (I : Ideal A) (b : ι → A) (t : ι → I)
    (w : Fin (k + 1) → ι) : wordCorrectionAddHom k I b t w = wordCorrection b t w := rfl

variable {k : ℕ} {I : Ideal A} {q : ι → A ⧸ I}

/-- Adding a kernel direction gives a joint lift; subtracting the base lift recovers
the direction. -/
def wordZeroLiftTranslation (hI : I ^ 2 = ⊥) (b : WordZeroLift k I q) :
    (wordCorrectionAddHom k I b.1).ker ≃ WordZeroLift k I q where
  toFun t := by
    have ht : wordCorrectionAddHom k I b.1 t.1 = 0 := t.property
    have hneg : wordCorrectionAddHom k I b.1 (-t.1) = 0 := by rw [map_neg, ht, neg_zero]
    have h := word_zero_lift_of_correction k hI b.1 (-t.1) fun w ↦
      (b.property.2 w).trans (congrFun hneg w).symm
    refine ⟨fun i ↦ b.1 i + (t.1 i : A), ?_, ?_⟩
    · intro i
      simpa only [Pi.neg_apply, Submodule.coe_neg, sub_neg_eq_add] using
        (h.1 i).trans (b.property.1 i)
    · simpa only [Pi.neg_apply, Submodule.coe_neg, sub_neg_eq_add] using h.2
  invFun c := by
    let d (i : ι) : I := ⟨c.1 i - b.1 i, eq_zero_iff_mem.mp (by
      rw [map_sub, c.property.1 i, b.property.1 i, sub_self])⟩
    refine ⟨d, ?_⟩
    change wordCorrectionAddHom k I b.1 d = 0
    have hneg : wordCorrectionAddHom k I b.1 (-d) = 0 := by
      funext w
      have h := prod_sub_eq_sub_wordCorrection hI b.1 (-d) w
      have hprod : (∏ j, (b.1 (w j) - ((-d) (w j) : A))) = ∏ j, c.1 (w j) := by
        apply Finset.prod_congr rfl
        intro j _
        change b.1 (w j) - -(c.1 (w j) - b.1 (w j)) = c.1 (w j)
        abel
      rw [hprod, c.property.2 w, b.property.2 w, zero_sub] at h
      exact neg_eq_zero.mp h.symm
    rw [map_neg] at hneg
    exact neg_eq_zero.mp hneg
  left_inv t := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact add_sub_cancel_left _ _
  right_inv c := by
    apply Subtype.ext
    funext i
    change b.1 i + (c.1 i - b.1 i) = c.1 i
    abel

/-- The forward coordinate is literal addition at the chosen lift. -/
@[simp]
theorem wordZeroLiftTranslation_apply (hI : I ^ 2 = ⊥) (b : WordZeroLift k I q)
    (t : (wordCorrectionAddHom k I b.1).ker) (i : ι) :
    (wordZeroLiftTranslation hI b t).1 i = b.1 i + (t.1 i : A) := rfl

/-- The reverse coordinate is the literal difference of the two lifts. -/
@[simp]
theorem wordZeroLiftTranslation_symm_apply (hI : I ^ 2 = ⊥) (b c : WordZeroLift k I q) (i : ι) :
    ((wordZeroLiftTranslation hI b).symm c).1 i = c.1 i - b.1 i := rfl

end Ideal.Quotient
