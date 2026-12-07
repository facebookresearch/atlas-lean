/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.CardEmbedding
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Without-replacement bounds for uniform random injections

A uniform injection between finite types is the uniform PMF on their embedding type.
The probability that its image lies in a fixed target finset is a ratio of falling
factorials. It is at most the probability of the same event for independent uniform draws.

## References

* M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*, STOC 2022, arXiv:2111.00602v2,
  §5.3, for the without-replacement bound.
-/

public section

open scoped ENNReal

namespace PMF

variable {T α : Type*} [Fintype T] [Fintype α] [Nonempty (T ↪ α)]

private def embeddingInFinsetEquiv (s : Finset α) :
    ↥({e : T ↪ α | ∀ i, e i ∈ s} : Set (T ↪ α)) ≃ (T ↪ ↥s) where
  toFun e := ⟨fun i => ⟨e.1 i, e.2 i⟩, fun _ _ h => e.1.injective (congrArg Subtype.val h)⟩
  invFun f := ⟨⟨fun i => (f i).1, fun _ _ h => f.injective (Subtype.ext h)⟩, fun i => (f i).2⟩
  left_inv _ := Subtype.ext (DFunLike.ext _ _ fun _ => rfl)
  right_inv _ := DFunLike.ext _ _ fun _ => rfl

/-- The all-in event counts injections into the target finset and divides by the number
of injections into the ambient type. In particular the numerator vanishes when `s` is too small. -/
theorem toOuterMeasure_uniformFintype_embedding_eq_descFactorial (s : Finset α) :
    (uniformFintype (T ↪ α)).toOuterMeasure {e | ∀ i, e i ∈ s} =
      (s.card.descFactorial (Fintype.card T) : ℝ≥0∞) /
        ((Fintype.card α).descFactorial (Fintype.card T) : ℝ≥0∞) := by
  classical
  have hs : Fintype.card ↥({e : T ↪ α | ∀ i, e i ∈ s} : Set (T ↪ α)) =
      s.card.descFactorial (Fintype.card T) := by
    simpa only [Fintype.card_embedding_eq, Fintype.card_coe] using
      Fintype.card_congr (embeddingInFinsetEquiv (T := T) s)
  rw [toOuterMeasure_uniformFintype_apply, hs, Fintype.card_embedding_eq]

private theorem descFactorial_mul_pow_le {q n : ℕ} (hqn : q ≤ n) (k : ℕ) :
    q.descFactorial k * n ^ k ≤ n.descFactorial k * q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (q - k) * n ≤ (n - k) * q := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm q n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hqn) _
    simp only [Nat.descFactorial_succ, pow_succ]
    calc
      (q - k) * q.descFactorial k * (n ^ k * n) =
          (q.descFactorial k * n ^ k) * ((q - k) * n) := by ac_rfl
      _ ≤ (n.descFactorial k * q ^ k) * ((n - k) * q) := Nat.mul_le_mul ih hstep
      _ = (n - k) * n.descFactorial k * (q ^ k * q) := by ac_rfl

/-- **Without-replacement bound for uniform injections.** For finite types `T` and `α`
with an injection `T ↪ α` available, the probability that the image of a uniform injection is
contained in `s` is at most `(|s| / |α|)^|T|`. If `T` is empty, both sides are `1`. -/
theorem toOuterMeasure_uniformFintype_embedding_le_pow (s : Finset α) :
    (uniformFintype (T ↪ α)).toOuterMeasure {e | ∀ i, e i ∈ s} ≤
      ((s.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)) ^ Fintype.card T := by
  classical
  by_cases hT : Fintype.card T = 0
  · rw [toOuterMeasure_uniformFintype_embedding_eq_descFactorial, hT]
    simp
  have hα₀ : Fintype.card α ≠ 0 := fun h =>
    hT (Nat.eq_zero_of_le_zero (h ▸ Fintype.card_le_of_embedding
      (Classical.choice ‹Nonempty (T ↪ α)›)))
  have divPow (x y : ℝ≥0∞) (k : ℕ) : (x / y) ^ k = x ^ k / y ^ k := by
    simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  rw [toOuterMeasure_uniformFintype_embedding_eq_descFactorial, divPow]
  have htotal : (Fintype.card α).descFactorial (Fintype.card T) ≠ 0 := by
    rw [← Fintype.card_embedding_eq (α := T) (β := α)]
    exact Fintype.card_ne_zero
  have htotal' : ((Fintype.card α).descFactorial (Fintype.card T) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast htotal
  have hα : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast hα₀
  have hpow : (Fintype.card α : ℝ≥0∞) ^ Fintype.card T ≠ 0 := pow_ne_zero _ hα
  have hpowTop : (Fintype.card α : ℝ≥0∞) ^ Fintype.card T ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [ENNReal.div_le_iff' htotal' (ENNReal.natCast_ne_top _), ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl hpow) (Or.inl hpowTop)]
  exact_mod_cast descFactorial_mul_pow_le (Finset.card_le_univ s) (Fintype.card T)

end PMF
