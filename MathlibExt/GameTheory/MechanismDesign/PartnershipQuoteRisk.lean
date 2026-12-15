/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Robust buy-or-sell prices for a jointly owned asset -/

@[expose] public section
namespace MathlibExt.GameTheory.PartnershipQuoteRisk

/-- **Loss when either partner can be made the buyer.** A proposer owns fraction $s$ of
an asset valued at $v$ by that proposer. The other owner chooses either to buy the share
for $sp$ or sell the remaining share for $(1-s)p$. Loss is measured against retaining the
original share. The two possible losses at the whole-asset quote $p$ are $s(v-p)$ and
$(1-s)(p-v)$. No probability law or responder valuation is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.1, p. 194, models differing values in fair
division. The fractional buy-or-sell contract is defined here. -/
def loss (s p v : ℝ) (sell : Bool) := if sell then s * (v - p) else (1 - s) * (p - v)

/-- **Minimax dissolution price on a discrete menu.** Let $0<s<1$ be the proposer's ownership
fraction, and let $[l,h]$, with $l\le h$, be the interval of possible values the proposer assigns to
the whole asset. The continuous minimax price
is $t=sh+(1-s)l$ and its loss is $s(1-s)(h-l)$. Let $a≤t≤b$ be offered prices with no
other offered price strictly between them. The additional minimax loss is the smaller of
$s(t-a)$ and $(1-s)(b-t)$. Exactly the endpoints attaining that smaller penalty minimize
the worst loss; this includes a tie and the case $a=b=t$. Either responder choice is
admissible, and the worst case uses an endpoint valuation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.1, p. 194, introduces value-based division.
The minimax price and the cost of the restricted quote menu are proved here. -/
theorem quote (s l h : ℝ) (share : 0 < s) (rest : s < 1) (ord : l ≤ h) :
    let t := s * h + (1 - s) * l; let v := s * (1 - s) * (h - l)
    let risk := fun p => max (s * (h - p)) ((1 - s) * (p - l))
    (∀ p, IsGreatest {z | ∃ x ∈ Set.Icc l h, ∃ b, z=loss s p x b} (risk p)) ∧
      (∀ p, v ≤ risk p ∧ (risk p=v ↔ p=t)) ∧
      ∀ (M : Set ℝ), ∀ a ∈ M, ∀ b ∈ M, a ≤ t → t ≤ b → (∀ p ∈ M, p ≤ a ∨ b ≤ p) →
        let L := s * (t - a); let R := (1 - s) * (b - t)
        IsLeast (risk '' M) (v + min L R) ∧ ∀ p ∈ M,
          risk p=v + min L R ↔ (p=a ∧ L ≤ R) ∨ (p=b ∧ R ≤ L) := by
  intro t v risk
  have one : 0 < 1 - s := by linarith
  have left p (low : p ≤ t) : risk p=v + s * (t - p) := by
    dsimp [risk, v, t] at low ⊢; rw [max_eq_left (by linarith)]; ring
  have right p (hi : t ≤ p) : risk p=v + (1 - s) * (p - t) := by
    dsimp [risk, v, t] at hi ⊢; rw [max_eq_right (by linarith)]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro p; constructor
    · rcases le_total (s * (h - p)) ((1 - s) * (p - l)) with z|z
      · exact ⟨l,⟨le_rfl, ord⟩, false, max_eq_right z⟩
      · exact ⟨h,⟨ord, le_rfl⟩, true, max_eq_left z⟩
    · rintro _ ⟨x,⟨lo, hi⟩, b, rfl⟩; cases b <;> dsimp [loss, risk]
      · exact (mul_le_mul_of_nonneg_left (by linarith) one.le).trans (le_max_right ..)
      · exact (mul_le_mul_of_nonneg_left (by linarith) share.le).trans (le_max_left ..)
  · intro p; rcases le_total p t with z|z
    · rw [left p z]; constructor
      · linarith [mul_nonneg share.le (sub_nonneg.mpr z)]
      · constructor
        · intro e; have eq : s * (t - p)=0 := by linarith
          exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left share.ne')).symm
        · rintro rfl; ring
    · rw [right p z]; constructor
      · linarith [mul_nonneg one.le (sub_nonneg.mpr z)]
      · constructor
        · intro e; have eq : (1 - s) * (p - t)=0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left one.ne')
        · rintro rfl; ring
  · intro M a ma b mb at' tb gap L R
    have lm : risk a=v + L := left a at'; have rm : risk b=v + R := right b tb
    have low p (mp : p ∈ M) : v + min L R ≤ risk p := by
      rcases gap p mp with z|z
      · rw [left p (z.trans at')]
        nlinarith [min_le_left L R, mul_nonneg share.le (sub_nonneg.mpr z)]
      · rw [right p (tb.trans z)]
        nlinarith [min_le_right L R, mul_nonneg one.le (sub_nonneg.mpr z)]
    constructor
    · constructor
      · rcases le_total L R with z|z
        · exact ⟨a, ma, lm.trans (by rw [min_eq_left z])⟩
        · exact ⟨b, mb, rm.trans (by rw [min_eq_right z])⟩
      · rintro _ ⟨p, mp, rfl⟩; exact low p mp
    · intro p mp; constructor
      · intro eq; rcases gap p mp with z|z
        · left; have same : p=a := by
            by_contra e; have h := mul_pos share (sub_pos.mpr (lt_of_le_of_ne z e))
            rw [left p (z.trans at')] at eq; dsimp [L] at *; linarith [min_le_left L R]
          subst p; refine ⟨rfl, ?_⟩; linarith [min_le_right L R]
        · right; have same : b=p := by
            by_contra e; have h := mul_pos one (sub_pos.mpr (lt_of_le_of_ne z e))
            rw [right p (tb.trans z)] at eq; dsimp [R] at *; linarith [min_le_right L R]
          subst p; refine ⟨rfl, ?_⟩; linarith [min_le_left L R]
      · rintro (⟨rfl, z⟩|⟨rfl, z⟩)
        · rwa [min_eq_left z]
        · rwa [min_eq_right z]

end MathlibExt.GameTheory.PartnershipQuoteRisk
