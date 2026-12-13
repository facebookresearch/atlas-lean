/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Opening guarantees for a four-coupon draft -/

@[expose] public section
namespace MathlibExt.GameTheory.FourCouponDraft

/-- **Guaranteed receipts from opening at either end.** Four nonnegative coupons
in order have face values $a,b,c,d$. Two players alternate taking an end and keep
their own receipts. After the opening, the opponent chooses which pair to leave;
the opener takes its better coupon from that pair. Total receipts are fixed, so
minimizing what is left to the opener maximizes the opponent's own receipts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, explains evaluation from
future choices. The four-coupon payoffs are specified here. -/
def guarantees (a b c d : ℝ) :=
  (a + min (max c d) (max b c), d + min (max a b) (max b c))

/-- **With parity totals fixed, only one opening can beat its parity guarantee.**
Let $E=a+c$ and $O=b+d$. The attainable ordered guarantee pairs are precisely the
segments from $(E,O)$ to $(E+O/2,O)$ and to $(E,O+E/2)$. Thus knowing just the
parity totals justifies always opening left exactly when $E≥2O$. The largest
possible optimized receipt is the larger parity total plus half the smaller one.
The construction allows zero-value coupons and arbitrary equalities among values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, gives the backward
comparison convention. The joint frontier and its certificates are derived here. -/
theorem frontier (E O : ℝ) (en : 0 ≤ E) (on' : 0 ≤ O) :
    let fits := fun l r : ℝ => ∃ a b c d : ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧
      a + c=E ∧ b + d=O ∧ guarantees a b c d=(l, r)
    (∀ l r, fits l r ↔ (E≤l ∧ l≤E + O / 2 ∧ r=O) ∨ (l=E ∧ O≤r ∧ r≤O + E / 2)) ∧
      ((∀ l r, fits l r → r≤l) ↔ 2 * O≤E) ∧
      IsGreatest {v | ∃ l r, fits l r ∧ v=max l r} (max E O + min E O / 2) := by
  intro fits
  have fold (x y z : ℝ) : min (max x y) (max z x)=max x (min y z) := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have pairForm a b c d : guarantees a b c d=(a + max c (min d b), d + max b (min a c)) := by
    dsimp [guarantees]; rw [fold, max_comm a b, max_comm b c, fold]
  have form l r : fits l r ↔ (E≤l ∧ l≤E + O / 2 ∧ r=O) ∨ (l=E ∧ O≤r ∧ r≤O + E / 2) := by
    constructor
    · rintro ⟨a, b, c, d, an, bn, cn, dn, e, o, pair⟩
      have first := congrArg Prod.fst pair; have last := congrArg Prod.snd pair
      rw [pairForm] at first last; dsimp only at first last
      have m₁ : min d b≤O / 2 := by rcases le_total d b with h | h <;> simp [h] <;> linarith
      have m₂ : min a c≤E / 2 := by rcases le_total a c with h | h <;> simp [h] <;> linarith
      rcases le_total c b with cb|bc
      · left; rw [max_eq_left ((min_le_right _ _).trans cb)] at last
        rcases le_total c (min d b) with h | h
        · rw [max_eq_right h] at first; exact ⟨by linarith, by linarith, by linarith⟩
        · rw [max_eq_left h] at first; exact ⟨by linarith, by linarith, by linarith⟩
      · right; rw [max_eq_left ((min_le_right _ _).trans bc)] at first
        rcases le_total b (min a c) with h | h
        · rw [max_eq_right h] at last; exact ⟨by linarith, by linarith, by linarith⟩
        · rw [max_eq_left h] at last; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro (⟨lo, hi, er⟩|⟨el, lo, hi⟩)
      · rw [er]
        refine ⟨E, l - E, 0, O - (l - E), en, by linarith, le_rfl, by linarith,
          by ring, by ring, ?_⟩
        rw [pairForm, min_eq_right (by linarith : l - E≤O - (l - E)), min_eq_right en,
          max_eq_right (sub_nonneg.mpr lo), max_eq_left (sub_nonneg.mpr lo)]; congr 1 <;> ring
      · rw [el]
        refine ⟨E - (r - O), 0, r - O, O, by linarith, le_rfl, by linarith, on',
          by ring, by ring, ?_⟩
        rw [pairForm, min_eq_right on', min_eq_right (by linarith : r - O≤E - (r - O)),
          max_eq_left (sub_nonneg.mpr lo), max_eq_right (sub_nonneg.mpr lo)]; congr 1 <;> ring
  have east : fits (E + O / 2) O := (form ..).2 (Or.inl ⟨by linarith, le_rfl, rfl⟩)
  have west : fits E (O + E / 2) := (form ..).2 (Or.inr ⟨rfl, by linarith, le_rfl⟩)
  refine ⟨form, ?_,⟨?_, ?_⟩⟩
  · constructor
    · intro all; have := all _ _ west; linarith
    · intro scale l r f; rcases (form ..).1 f with h | h <;> grind
  · rcases le_total E O with h | h
    · exact ⟨E, O + E / 2, west, by grind⟩
    · exact ⟨E + O / 2, O, east, by grind⟩
  · rintro _ ⟨l, r, f, rfl⟩; rcases (form ..).1 f with h | h <;> grind

end MathlibExt.GameTheory.FourCouponDraft
