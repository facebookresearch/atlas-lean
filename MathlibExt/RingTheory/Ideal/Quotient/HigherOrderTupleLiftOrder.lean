/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.Quotient.HigherOrderTupleLiftTranslation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Relaxing the order of word-vanishing lifts

At a fixed quotient tuple, a lift with vanishing words of length `k + 1` is also a lift
with vanishing words of length `l + 1` for `k ≤ l`. For a square-zero ideal, the direction
kernels based at such a lift have a corresponding inclusion. Both translation and subtraction
commute with the inclusions.
-/

@[expose] public section

open scoped BigOperators

namespace Ideal.Quotient

variable {A ι : Type*} [CommRing A] {I : Ideal A} {q : ι → A ⧸ I} {k l : ℕ}

/-- Vanishing of every word of a given length implies vanishing at every greater length. -/
theorem prod_word_eq_zero_of_le (a : ι → A) (h : k ≤ l)
    (ha : ∀ w : Fin (k + 1) → ι, (∏ j, a (w j)) = 0) :
    ∀ w : Fin (l + 1) → ι, (∏ j, a (w j)) = 0 := by
  induction h with
  | refl => exact ha
  | step _ ih =>
    intro w
    rw [Fin.prod_univ_castSucc]
    exact (congrArg (· * a (w (Fin.last _))) (ih (w ∘ Fin.castSucc))).trans (zero_mul _)

/-- The inclusion of the more constrained lift fiber into the less constrained one. -/
def wordZeroLiftOrderInclusion (h : k ≤ l) : WordZeroLift k I q ↪ WordZeroLift l I q where
  toFun b := ⟨b.1, b.2.1, prod_word_eq_zero_of_le b.1 h b.2.2⟩
  inj' := fun _ _ e ↦ Subtype.ext (congrArg (fun b : WordZeroLift l I q ↦ b.1) e)

/-- Relaxing the order keeps every representative literally unchanged. -/
@[simp]
theorem wordZeroLiftOrderInclusion_apply (h : k ≤ l) (b : WordZeroLift k I q) (i : ι) :
    (wordZeroLiftOrderInclusion h b).1 i = b.1 i := by
  unfold wordZeroLiftOrderInclusion
  rfl

/-- At a shorter-word lift, a direction in the shorter-word kernel also belongs to the
longer-word kernel. The direction is unchanged as a tuple of ideal elements. -/
def wordZeroDirectionOrderInclusion (hI : I ^ 2 = ⊥) (h : k ≤ l) (b : WordZeroLift k I q) :
    (wordCorrectionAddHom k I b.1).ker →+ (wordCorrectionAddHom l I b.1).ker where
  toFun t := ⟨t.1, by
    let c := wordZeroLiftTranslation hI b t
    let d := (wordZeroLiftTranslation hI (wordZeroLiftOrderInclusion h b)).symm
      (wordZeroLiftOrderInclusion h c)
    have hd : d.1 = t.1 := by
      funext i
      apply Subtype.ext
      rw [wordZeroLiftTranslation_symm_apply, wordZeroLiftOrderInclusion_apply,
        wordZeroLiftOrderInclusion_apply]
      change (wordZeroLiftTranslation hI b t).1 i - b.1 i = (t.1 i : A)
      rw [wordZeroLiftTranslation_apply, add_sub_cancel_left]
    exact hd ▸ d.2⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- The included direction has exactly the original coordinates in the ideal. -/
@[simp]
theorem wordZeroDirectionOrderInclusion_apply (hI : I ^ 2 = ⊥) (h : k ≤ l)
    (b : WordZeroLift k I q) (t : (wordCorrectionAddHom k I b.1).ker) (i : ι) :
    (wordZeroDirectionOrderInclusion hI h b t).1 i = t.1 i := rfl

/-- Inclusion commutes with translation by a direction. -/
theorem wordZeroLiftOrderInclusion_translation (hI : I ^ 2 = ⊥) (h : k ≤ l)
    (b : WordZeroLift k I q) (t : (wordCorrectionAddHom k I b.1).ker) :
    wordZeroLiftOrderInclusion h (wordZeroLiftTranslation hI b t) =
      wordZeroLiftTranslation hI (wordZeroLiftOrderInclusion h b)
        (wordZeroDirectionOrderInclusion hI h b t) := Subtype.ext rfl

/-- Inverse translation commutes with inclusion, reading the same difference of lifts. -/
theorem wordZeroLiftOrderInclusion_translation_symm (hI : I ^ 2 = ⊥) (h : k ≤ l)
    (b c : WordZeroLift k I q) :
    wordZeroDirectionOrderInclusion hI h b ((wordZeroLiftTranslation hI b).symm c) =
      (wordZeroLiftTranslation hI (wordZeroLiftOrderInclusion h b)).symm
        (wordZeroLiftOrderInclusion h c) := Subtype.ext rfl

end Ideal.Quotient
