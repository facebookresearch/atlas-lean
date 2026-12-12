/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Combinatorics.Additive.MPTQSets
import MathlibExt.Combinatorics.Additive.MPTQSetsOneNegative
import MathlibExt.Combinatorics.Additive.MPTQSetsTwoNegative
import MathlibExt.Combinatorics.Additive.SmallSumDominantRealSets

/-!
# Five-element sets with more products than quotients

For the same-sign case, the natural logarithm converts products and quotients to sums and
differences. The mixed-sign cases use the separate one- and two-negative-element bounds,
with negation to exchange positive and negative elements if necessary.

## References

* Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*, INTEGERS 24
  (2024), Article A96, Theorem 3 and Lemmas 4 and 5.
  https://math.colgate.edu/~integers/y96/y96.pdf
-/

noncomputable section

namespace MetaMathlibExt

open scoped Pointwise

private theorem isMPTQSet_neg_iff {A : Finset ℝ} : IsMPTQSet (-A) ↔ IsMPTQSet A := by
  have hmul : (-A) * (-A) = A * A := by
    change Finset.image₂ (· * ·) (-A) (-A) = Finset.image₂ (· * ·) A A
    simp only [← Finset.image_neg_eq_neg, Finset.image₂_image_left,
      Finset.image₂_image_right, neg_mul_neg]
  have hdiv : (-A) / (-A) = A / A := by
    change Finset.image₂ (· / ·) (-A) (-A) = Finset.image₂ (· / ·) A A
    simp only [← Finset.image_neg_eq_neg, Finset.image₂_image_left,
      Finset.image₂_image_right, neg_div_neg_eq]
  simp only [IsMPTQSet, Finset.mem_neg', neg_zero, hmul, hdiv]

/-- **Logarithmic test for positive MPTQ sets.** Let $A$ be a finite set of positive real
numbers and write $L = \{\log a : a \in A\}$. Then $A$ has more products than quotients if and
only if the difference set $L-L$ has strictly fewer elements than the sumset $L+L$. The
strictly increasing natural logarithm preserves the cardinalities of $A\cdot A$ and $A/A$,
and converts products and quotients into sums and differences.

Source: Hùng Việt Chu, *On sets with more products than quotients*, Rocky Mountain Journal of
Mathematics 50 (2020), 499–512, Lemmas 3.13 and 3.14, https://arxiv.org/abs/1908.00057. -/
public theorem isMPTQSet_iff_card_log_sub_lt_card_log_add {A : Finset ℝ}
    (hpos : ∀ x ∈ A, 0 < x) :
    IsMPTQSet A ↔ ((A.image Real.log) - (A.image Real.log)).card <
      ((A.image Real.log) + (A.image Real.log)).card := by
  let S := A.image Real.log
  have card_log {T : Finset ℝ} (hT : ∀ x ∈ T, 0 < x) : (T.image Real.log).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    exact Real.log_injOn_pos (hT x hx) (hT y hy) h
  have hadd : (A * A).image Real.log = S + S := by
    change (Finset.image₂ (· * ·) A A).image Real.log =
      Finset.image₂ (· + ·) (A.image Real.log) (A.image Real.log)
    rw [Finset.image_image₂, Finset.image₂_image_left, Finset.image₂_image_right]
    exact Finset.image₂_congr fun a ha b hb => Real.log_mul (hpos a ha).ne' (hpos b hb).ne'
  have hsub : (A / A).image Real.log = S - S := by
    change (Finset.image₂ (· / ·) A A).image Real.log =
      Finset.image₂ (· - ·) (A.image Real.log) (A.image Real.log)
    rw [Finset.image_image₂, Finset.image₂_image_left, Finset.image₂_image_right]
    exact Finset.image₂_congr fun a ha b hb => Real.log_div (hpos a ha).ne' (hpos b hb).ne'
  have hmul := card_log (T := A * A) fun _ hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    exact mul_pos (hpos a ha) (hpos b hb)
  have hdiv := card_log (T := A / A) fun _ hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_div.mp hx
    exact div_pos (hpos a ha) (hpos b hb)
  have hz : 0 ∉ A := fun h => (lt_irrefl 0) (hpos 0 h)
  change IsMPTQSet A ↔ (S - S).card < (S + S).card
  rw [← hadd, ← hsub, hmul, hdiv]
  simp [IsMPTQSet, hz]

private theorem not_isMPTQSet_of_card_five_pos_from_comparison
    (additiveFive : ∀ S : Finset ℝ, S.card = 5 → (S + S).card ≤ (S - S).card)
    {A : Finset ℝ} (hcard : A.card = 5) (hpos : ∀ x ∈ A, 0 < x) : ¬ IsMPTQSet A := by
  have hLog : (A.image Real.log).card = A.card :=
    Finset.card_image_of_injOn fun x hx y hy h => Real.log_injOn_pos (hpos x hx) (hpos y hy) h
  exact fun h => (not_lt_of_ge (additiveFive _ (hLog.trans hcard)))
    ((isMPTQSet_iff_card_log_sub_lt_card_log_add hpos).mp h)

private theorem not_isMPTQSet_of_card_eq_five_from_comparison
    (additiveFive : ∀ S : Finset ℝ, S.card = 5 → (S + S).card ≤ (S - S).card)
    {A : Finset ℝ} (hcard : A.card = 5) : ¬ MetaMathlibExt.IsMPTQSet A := by
  by_cases hzero : (0 : ℝ) ∈ A
  · exact not_isMPTQSet_of_zero_mem hzero
  have smallCase {B : Finset ℝ} (hcardB : B.card = 5) (hz : (0 : ℝ) ∉ B)
      (hn : (B.filter (· < 0)).card ≤ 2) : ¬ IsMPTQSet B := by
    obtain h | h | h : (B.filter (· < 0)).card = 0 ∨ (B.filter (· < 0)).card = 1 ∨
        (B.filter (· < 0)).card = 2 := by omega
    · apply not_isMPTQSet_of_card_five_pos_from_comparison additiveFive hcardB
      intro x hx
      refine lt_of_le_of_ne (le_of_not_gt ?_) (ne_of_mem_of_not_mem hx hz).symm
      intro hxneg
      have hx' : x ∈ B.filter (· < 0) := Finset.mem_filter.mpr ⟨hx, hxneg⟩
      rw [Finset.card_eq_zero.mp h] at hx'
      exact Finset.notMem_empty x hx'
    · exact not_isMPTQSet_of_card_five_one_neg hcardB h
    · exact not_isMPTQSet_of_card_five_two_neg hcardB h
  by_cases hsmall : (A.filter (· < 0)).card ≤ 2
  · exact smallCase hcard hzero hsmall
  -- With zero absent, negation carries the complement of the negative part to the negative part.
  have hfilter : (-A).filter (· < 0) = -(A.filter (fun x => ¬ x < 0)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_neg']
    refine and_congr_right fun hx => ⟨fun h => (neg_pos.mpr h).not_gt, fun h => ?_⟩
    exact neg_pos.mp (lt_of_le_of_ne (le_of_not_gt h) (ne_of_mem_of_not_mem hx hzero).symm)
  have hsmallNeg : ((-A).filter (· < 0)).card ≤ 2 := by
    rw [hfilter, Finset.card_neg]
    have hc := Finset.card_filter_add_card_filter_not (s := A) (p := (· < 0))
    omega
  have hzNeg : (0 : ℝ) ∉ -A := by simpa only [Finset.mem_neg', neg_zero] using hzero
  have hcardNeg : (-A).card = 5 := (Finset.card_neg A).trans hcard
  exact fun hM => smallCase hcardNeg hzNeg hsmallNeg (isMPTQSet_neg_iff.mpr hM)

/-- **No MPTQ set has five elements.** No set of five real numbers is an MPTQ set.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Theorem 3 (`integers-2024-A96-thm-3`). -/
public theorem not_isMPTQSet_of_card_eq_five {A : Finset ℝ} (hcard : A.card = 5) :
    ¬ IsMPTQSet A :=
  not_isMPTQSet_of_card_eq_five_from_comparison
    AdditiveCombinatorics.SmallSumDominantSets.card_add_le_card_sub_of_card_eq_five hcard

end MetaMathlibExt
