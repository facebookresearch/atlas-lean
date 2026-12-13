/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Severance quotes and gaps between review dates -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SeveranceReviewCalendar

/-- **Expected cost of protecting a position until a specified review date.** A firm
honors the match until the date unless the worker has already left. Accumulated
expected carrying losses are $A$; with probability $p$ the match is still active
and the firm must pay a severance amount $f$ to terminate. Costs of the two events
are added in expectation; $p$ is unconditional from the date the plan is chosen.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
actions. The termination calendar and costs are specified here. -/
def cost (A p f : ℝ) := A + p * f

/-- **One quote detects the worst loss from a whole gap in the severance calendar.**
At the two surviving dates let costs before severance be $A≤B$, with strictly
decreasing survival chances $1≥p>q≥0$. Each omitted date has cost $C$ between
$A,B$ and survival $s$ strictly between $q,p$. A nonnegative severance quote is
common to every date. Relative to the better endpoint, the greatest saving from
any omitted date is detected at the same quote $(B-A)/(p-q)$. Each strictly
positive saving peaks uniquely there. An omitted date can help exactly when the
carrying cost per unit survival decrease before it is smaller than after it;
the size of the peak weights that rate gap by both survival changes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses payoff
comparisons. The common worst quote and the review-date test are derived here. -/
theorem gap {I : Type*} (A B p q : ℝ) (cp : 0 ≤ A) (ab : A ≤ B) (qp : 0 ≤ q)
    (pq : q < p) (pu : p ≤ 1) (C s : I → ℝ) (carry : ∀ i, A ≤ C i ∧ C i ≤ B)
    (surv : ∀ i, q < s i ∧ s i < p) :
    let F := (B - A) / (p - q)
    let save := fun i f => max 0 (min (cost A p f) (cost B q f) - cost (C i) (s i) f)
    0≤F ∧ cost A p F=cost B q F ∧ (∀ i, 0≤cost (C i) (s i) 0 ∧ s i ∈ Set.Icc 0 1) ∧
      ∀ i, let u := (C i - A) / (p - s i); let v := (B - C i) / (s i - q)
        0≤u ∧ 0≤v ∧ save i F=max 0 ((p - s i) * (s i - q) / (p - q) * (v - u)) ∧
          (u<v ↔ ∃ f : ℝ, 0≤f ∧ 0<save i f) ∧ ∀ f : ℝ, 0≤f →
          save i f≤save i F ∧ (0<save i F → (save i f=save i F ↔ f=F)) := by
  intro F save; have pos := sub_pos.mpr pq
  have fe : F * (p - q)=B - A := div_mul_cancel₀ _ pos.ne'
  have fn := div_nonneg (sub_nonneg.mpr ab) pos.le
  have tie : cost A p F=cost B q F := by dsimp [cost]; linarith only [fe]
  refine ⟨fn, tie, ?_, ?_⟩
  · intro i; exact ⟨by dsimp [cost]; linarith [(carry i).1], (qp.trans (surv i).1.le),
        (surv i).2.le.trans pu⟩
  · intro i u v; obtain ⟨left, right⟩ := surv i
    have lp := sub_pos.mpr left; have rp := sub_pos.mpr right
    have ue : u * (p - s i)=C i - A := div_mul_cancel₀ _ rp.ne'
    have ve : v * (s i - q)=B - C i := div_mul_cancel₀ _ lp.ne'
    let w := (p - s i) * (s i - q) / (p - q)
    have wp : 0<w := div_pos (mul_pos rp lp) pos
    have peak : cost A p F - cost (C i) (s i) F=w * (v - u) := by
      have e : w * (p - q)=(p - s i) * (s i - q) := div_mul_cancel₀ _ pos.ne'
      apply mul_right_cancel₀ pos.ne'; dsimp [cost]
      nlinarith only [congrArg ((p - s i)*·) fe, congrArg ((p - s i)*·) ve,
        congrArg ((s i - q)*·) ue, congrArg ((v - u)*·) e]
    have top : save i F=max 0 (w * (v - u)) := by dsimp [save]; rw [← tie, min_self, peak]
    have strict f (ne : f≠F) :
        min (cost A p f) (cost B q f) - cost (C i) (s i) f<w * (v - u) := by
      rw [← peak]; rcases lt_or_gt_of_ne ne with l|r
      · have e := min_le_left (cost A p f) (cost B q f); dsimp [cost] at e ⊢
        nlinarith only [e, mul_pos rp (sub_pos.mpr l)]
      · rw [tie]; have e := min_le_right (cost A p f) (cost B q f); dsimp [cost] at e ⊢
        nlinarith only [e, mul_pos lp (sub_pos.mpr r)]
    have bound f : save i f≤save i F := by
      by_cases eq : f=F
      · rw [eq]
      · rw [top]; exact max_le_max_left _ (strict _ eq).le
    refine ⟨div_nonneg (sub_nonneg.mpr (carry i).1) rp.le,
      div_nonneg (sub_nonneg.mpr (carry i).2) lp.le, top, ?_, ?_⟩
    · constructor
      · intro lt
        exact ⟨F, fn, (mul_pos wp (sub_pos.mpr lt)).trans_le (by rw [top]; exact le_max_right ..)⟩
      · rintro ⟨f, _, hit⟩; have z := hit.trans_le (bound f); rw [top] at z
        by_contra! no
        rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos wp.le (sub_nonpos.mpr no))] at z
        exact (lt_irrefl _ z)
    · intro f _; refine ⟨bound f, ?_⟩; intro hit; constructor
      · intro e; by_contra ne
        have le : w * (v - u)≤save i F := by rw [top]; exact le_max_right ..
        have low : save i f<save i F := max_lt hit ((strict _ ne).trans_le le)
        exact low.ne e
      · rintro rfl; rfl

end MathlibExt.GameTheory.SeveranceReviewCalendar
