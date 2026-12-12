/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Offers facing an incumbent's right to match -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PriorityMatchOffer

/-- **Challenger payoff when an incumbent can match.** A challenger may abstain for zero
or pay preparation cost $c$ and make an integer cash offer of at least the reserve. The
incumbent is available with known probability $p$ and, when available, matches every offer
at most its public limit $H$, including equality. A matched challenger receives a fixed
compensation $F$ instead of the asset; otherwise it buys at its own price and values the
asset at $v$. All parties know the matching limit before an offer is submitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, describes a single-item
auction. The distinct matching right and compensation rule are defined here. -/
def payoff (H : ℕ) (v p F c : ℝ) : Option ℕ → ℝ
  | none => 0
  | some b => (if b ≤ H then p * F + (1 - p) * (v - b) else v - b) - c

/-- **All optimal offers and the precise jump condition.** Let reserve $r$ be at most the
incumbent's limit $H$ and $0<p<1$. Only three actions can maximize payoff: abstain, offer
$r$, or jump to $H+1$. Before preparation cost, write $L=pF+(1-p)(v-r)$ and $J=v-(H+1)$
for the two gross offer values. The jump beats the reserve strictly exactly when the lost
surplus from matching, $p(v-r-F)$, exceeds the full price increment $H+1-r$. Abstention
is optimal exactly when both gross values are at most the preparation cost. All ties at
the jump and entry boundaries are kept. The result puts no probability law on bidder values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, supplies the single-item
setting. The reserve-versus-jump comparison with a matching right is proved here. -/
theorem offers (r H : ℕ) (rh : r ≤ H) (v p F c : ℝ) (prob : p ∈ Set.Ioo 0 1) :
    let ok : Option ℕ → Prop := fun a => ∀ b, a=some b → r ≤ b
    let best := fun a => ok a ∧ ∀ z, ok z → payoff H v p F c z ≤ payoff H v p F c a
    let L := p * F + (1 - p) * (v - r); let J := v - ((H : ℝ) + 1)
    let gain := p * (v - r - F); let jump := (H : ℝ) + 1 - r
    IsGreatest {w | ∃ a, ok a ∧ payoff H v p F c a=w} (max 0 (max (L - c) (J - c))) ∧
      ∀ a, best a ↔ (a=none ∧ L ≤ c ∧ J ≤ c) ∨ (a=some r ∧ c ≤ L ∧ gain ≤ jump) ∨
        (a=some (H + 1) ∧ c ≤ J ∧ jump ≤ gain) := by
  intro ok best L J gain jump
  have zero : ok none := by simp [ok]
  have low : ok (some r) := by simp [ok]
  have high : ok (some (H + 1)) := by simpa [ok] using (show r ≤ H + 1 by omega)
  have vl : payoff H v p F c (some r)=L - c := by simp [payoff, L, rh]
  have vh : payoff H v p F c (some (H + 1))=J - c := by simp [payoff, J]
  have gap : J - L=gain - jump := by dsimp [J, L, gain, jump]; ring
  let M := max 0 (max (L - c) (J - c))
  have bound a (valid : ok a) : payoff H v p F c a ≤ M := by
    cases a with
    | none => exact le_max_left ..
    | some b =>
      have rb := valid b rfl
      by_cases left : b ≤ H
      · apply le_trans _ ((le_max_left ..).trans (le_max_right ..))
        simp only [payoff, ite_eq_left left]; dsimp [L]
        have rr : (r : ℝ) ≤ b := by exact_mod_cast rb
        nlinarith only [mul_nonneg (sub_nonneg.mpr prob.2.le) (sub_nonneg.mpr rr)]
      · apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
        simp only [payoff, ite_eq_right left]; dsimp [J]
        have rr : (H : ℝ) + 1 ≤ b := by exact_mod_cast (show H + 1 ≤ b by omega)
        linarith
  have att : ∃ a, ok a ∧ payoff H v p F c a=M := by
    dsimp [M]; rcases le_total (L - c) (J - c) with j|l
    · rw [max_eq_right j]; rcases le_total 0 (J - c) with e|e
      · rw [max_eq_right e]; exact ⟨_, high, vh⟩
      · exact ⟨none, zero, (max_eq_left e).symm⟩
    · rw [max_eq_left l]; rcases le_total 0 (L - c) with e|e
      · rw [max_eq_right e]; exact ⟨_, low, vl⟩
      · exact ⟨none, zero, (max_eq_left e).symm⟩
  refine ⟨⟨att, by rintro _ ⟨a, valid, rfl⟩; exact bound a valid⟩, ?_⟩; intro a
  have opt : best a ↔ ok a ∧ payoff H v p F c a=M := by
    obtain ⟨x, h, eq⟩ := att; constructor
    · rintro ⟨v, b⟩; exact ⟨v, le_antisymm (bound _ v) (eq ▸ b x h)⟩
    · rintro ⟨v, eq⟩; exact ⟨v, fun z h => (bound _ h).trans_eq eq.symm⟩
  rw [opt]; cases a with
  | none => simp [zero, payoff, M]
  | some b =>
    constructor
    · rintro ⟨okb, e⟩; have rb := okb b rfl
      by_cases small : b ≤ H
      · have le : L - c ≤ M := (le_max_left ..).trans (le_max_right ..)
        have same : b=r := by
          by_contra ne; have lt : (r : ℝ) < b := by exact_mod_cast (show r < b by omega)
          simp only [payoff, ite_eq_left small] at e; dsimp [L] at le
          nlinarith only [le, e, mul_pos (sub_pos.mpr prob.2) (sub_pos.mpr lt)]
        subst b; rw [vl] at e; right; left; dsimp [M] at *; refine ⟨rfl, ?_, ?_⟩ <;> grind
      · have le : J - c ≤ M := (le_max_right ..).trans (le_max_right ..)
        have same : b=H + 1 := by
          by_contra ne; have lt : (H : ℝ) + 1 < b := by exact_mod_cast (show H + 1 < b by omega)
          simp only [payoff, ite_eq_right small] at e; dsimp [J] at le; linarith
        subst b; rw [vh] at e; right; right; dsimp [M] at *; refine ⟨rfl, ?_, ?_⟩ <;> grind
    · rintro (⟨e, _⟩|⟨e, enter, cheap⟩|⟨e, enter, highBid⟩)
      · contradiction
      · have same := Option.some.inj e; subst b; refine ⟨low, ?_⟩; rw [vl]; dsimp [M]; grind
      · have same := Option.some.inj e; subst b; refine ⟨high, ?_⟩; rw [vh]; dsimp [M]; grind

end MathlibExt.GameTheory.PriorityMatchOffer
