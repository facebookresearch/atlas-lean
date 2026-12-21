/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Inspection and realized refund rates -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RefundInspectionPeaks

/-- **Seller and buyer payoffs with an inspection-contingent refund.** Independently,
the seller chooses the probability $q$ that an item is sound and the buyer chooses
the probability $e$ of inspecting. A cash refund $r$ passes from seller to buyer
only on an inspected flaw. Each party bears half the square of its own effort.
All effort-independent components of the price and of use value are omitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses unilateral
comparisons. Inspection and quality under a common refund are specified here. -/
def utilities (r q e : ℝ) : ℝ × ℝ :=
  let bill := r * (1 - q) * e; (-bill - q ^ 2 / 2, bill - e ^ 2 / 2)

/-- **Inspection is greatest after the refund that maximizes realized returns.**
For every positive refund $r$, with both choices in $[0,1]$, the unique simultaneous
best responses are quality $r^2/(1+r^2)$ and inspection $r/(1+r^2)$. The same
inspection level at a second positive refund forces either the same refund or its
reciprocal; the reciprocal interchanges quality and the defect rate. Inspection is
uniquely maximized at one. The probability of actually returning a defective item,
not the amount of cash refunded, is uniquely maximized at $1/\sqrt{3}$. Thus across
the intervening range a larger inspection response need not mean more returns.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns best
responses. The two thresholds and the ambiguity of inspection are derived here. -/
theorem peaks :
    let Q := fun r : ℝ => r ^ 2 / (1 + r ^ 2); let I := fun r : ℝ => r / (1 + r ^ 2)
    let R := fun r => (1 - Q r) * I r; let a := 1 / Real.sqrt 3
    (∀ r>0,∀ q e : ℝ, (q ∈ Set.Icc 0 1 ∧ e ∈ Set.Icc 0 1 ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, (utilities r z e).1≤(utilities r q e).1) ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 1, (utilities r q z).2≤(utilities r q e).2) ↔ q=Q r ∧ e=I r) ∧
      0<a ∧ a<1 ∧ ∀ r>0, (∀ s>0, I s=I r ↔ s=r ∨ s=1 / r) ∧ Q (1 / r)=1 - Q r ∧
        I r≤I 1 ∧ (I r=I 1 ↔ r=1) ∧ R r≤R a ∧ (R r=R a ↔ r=a) := by
  intro Q I R a; have dp (r : ℝ) : 0<1 + r ^ 2 := by positivity
  have qual r : r * I r=Q r := by dsimp [I, Q]; ring
  have det r : r * (1 - Q r)=I r := by dsimp [I, Q]; field_simp [(dp r).ne']; ring
  have box r (hr : 0<r) : Q r ∈ Set.Icc (0 : ℝ) 1 ∧ I r ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [Q, I]; exact ⟨⟨by positivity, (div_le_one (dp r)).2 (by linarith)⟩,
      by positivity, (div_le_one (dp r)).2 (by nlinarith only [sq_nonneg (r - 1), hr])⟩
  have ap : 0<a := by dsimp [a]; positivity
  have aa : 3 * a ^ 2=1 := by
    dsimp [a]; field_simp; nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ)≤3)]
  refine ⟨?_, ap, by nlinarith only [ap, aa, sq_nonneg (a - 1)], ?_⟩
  · intro r hr q e; constructor
    · rintro ⟨_, _, best, inspect⟩; have z := best (Q r) (box r hr).1
      have w := inspect (I r) (box r hr).2
      dsimp [utilities] at z w
      have delta : (q - Q r) ^ 2 + (e - I r) ^ 2≤0 := by
        nlinarith only [z, w, congrArg (fun t : ℝ => t * (q - Q r)) (qual r),
          congrArg (fun t : ℝ => t * (e - I r)) (det r)]
      exact ⟨by nlinarith only [delta, sq_nonneg (q - Q r), sq_nonneg (e - I r)],
        by nlinarith only [delta, sq_nonneg (q - Q r), sq_nonneg (e - I r)]⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨(box r hr).1, (box r hr).2, ?_, ?_⟩ <;> intro z _ <;> dsimp [utilities]
      · nlinarith only [congrArg (fun t : ℝ => t * (z - Q r)) (qual r), sq_nonneg (z - Q r)]
      · nlinarith only [congrArg (fun t : ℝ => t * (z - I r)) (det r), sq_nonneg (z - I r)]
  · intro r hr
    have formula t : R t=t / (1 + t ^ 2) ^ 2 := by dsimp [R, Q, I]; field_simp [(dp t).ne']; ring
    let k := r / a; have kr : k * a=r := div_mul_cancel₀ _ ap.ne'
    have metric : ((1 + r ^ 2) ^ 2 * (1 + a ^ 2) ^ 2) * (R a - R r)=
        a ^ 5 * (k - 1) ^ 2 * (k ^ 2 + 2 * k + 9) := by
      rw [formula, formula,← kr]
      calc
        _ = a * ((1 + k ^ 2 * a ^ 2) ^ 2 - k * (1 + a ^ 2) ^ 2) := by
          field_simp [(dp a).ne', (dp (k * a)).ne']
        _ = _ := by
          rw [show a ^ 5=a * (a ^ 2) ^ 2 by ring, show a ^ 2=1 / 3 by linarith only [aa]]; ring
    have fac : 0<a ^ 5 * (k ^ 2 + 2 * k + 9) := by dsimp [k]; positivity
    have non : 0≤R a - R r := by
      apply nonneg_of_mul_nonneg_right _ (mul_pos (sq_pos_of_pos (dp r)) (sq_pos_of_pos (dp a)))
      rw [metric]; nlinarith only [mul_nonneg fac.le (sq_nonneg (k - 1))]
    refine ⟨?_, ?_, ?_, ?_, sub_nonneg.mp non, ?_⟩
    · intro s hs; dsimp [I]; rw [div_eq_div_iff (dp s).ne' (dp r).ne']; constructor
      · intro e; have f : (s - r) * (s * r - 1)=0 := by nlinarith only [e]
        rcases mul_eq_zero.mp f with v|v
        exacts [Or.inl (sub_eq_zero.mp v), Or.inr ((eq_div_iff hr.ne').2 (by linarith only [v]))]
      · rintro (rfl|rfl); exacts [rfl, by field_simp; ring]
    · dsimp [Q]; field_simp [hr.ne', (dp r).ne']; ring
    · dsimp [I]; norm_num; apply (div_le_iff₀ (dp r)).2; nlinarith only [sq_nonneg (r - 1)]
    · dsimp [I]; norm_num; rw [div_eq_div_iff (dp r).ne' (by norm_num)]; constructor
      · intro e; nlinarith only [e, sq_nonneg (r - 1)]
      · rintro rfl; norm_num
    · constructor
      · intro z; rw [z, sub_self, mul_zero] at metric
        have zero : k=1 := by
          by_contra ne; have g := mul_pos fac (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
          nlinarith only [metric, g]
        rw [zero, one_mul] at kr; exact kr.symm
      · rintro rfl; rfl

end MathlibExt.GameTheory.RefundInspectionPeaks
