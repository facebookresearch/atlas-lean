/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A price cliff in the sale of priority -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BiasedPriorityPass

/-- **Chance that the first customer gets the unit.** Each customer independently
buys a pass, with probabilities $x,y$. A sole buyer goes first; when both buy or
neither buys, the first customer wins with the same probability $q$. Each values
the unit at one and pays the posted price whenever it buys, including if it loses.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
randomization. The pass, fallback allocation and payment are specified here. -/
def wins (q x y : ℝ) := x * (1 - y) + q * (x * y + (1 - x) * (1 - y))

/-- **The best guaranteed pass receipts have two incompatible allocation limits.**
Fix the favored customer's fallback chance at two thirds. Below a fee of one third
both buy; strictly between one and two thirds they mix, with total purchase rate
one. Above two thirds nobody buys. At either boundary the seller must allow the
least favorable equilibrium. Thus two thirds is the supremum of the guaranteed
receipts but no fee attains it. For every small positive $e$, prices $1/3-e/2$
and $2/3-e$ yield the same receipts $2/3-e$; at the first the favored customer
wins with probability two thirds, whereas at the second its winning probability
is $4e-3e²$. The claim compares all independent mixed unilateral deviations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
choices. The pass prices, equilibria and guaranteed receipts are derived here. -/
theorem market : let I := Set.Icc (0 : ℝ) 1; let W := wins (2 / 3)
    let eq := fun p x y => x ∈ I ∧ y ∈ I ∧
      (∀ z ∈ I, W z y - p * z≤W x y - p * x) ∧ (∀ z ∈ I, 1 - W x z - p * z≤1 - W x y - p * y)
    let G := fun p : ℝ => if p<1 / 3 then 2 * p else if p<2 / 3 then p else 0
    (∀ p≥0, IsLeast {r | ∃ x y, eq p x y ∧ r=p * (x + y)} (G p)) ∧
      (∀ p ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3),∀ x y, eq p x y ↔ x=2 - 3 * p ∧ y=3 * p - 1) ∧
      IsLUB {r | ∃ p≥0, r=G p} (2 / 3) ∧ (∀ p≥0, G p<2 / 3) ∧
      ∀ e ∈ Set.Ioo (0 : ℝ) (1 / 3), G (1 / 3 - e / 2)=2 / 3 - e ∧ G (2 / 3 - e)=2 / 3 - e ∧
        eq (1 / 3 - e / 2) 1 1 ∧ eq (2 / 3 - e) (3 * e) (1 - 3 * e) ∧
          W 1 1=2 / 3 ∧ W (3 * e) (1 - 3 * e)=4 * e - 3 * e ^ 2 := by
  intro I W eq G
  let opt := fun (a x : ℝ) => x ∈ I ∧ (0<a → x=1) ∧ (a<0 → x=0)
  have linear a x (ix : x ∈ I) : (∀ z ∈ I, z * a≤x * a) ↔ opt a x := by
    constructor
    · intro h; refine ⟨ix, ?_, ?_⟩
      · intro ha; have s := h 1 ⟨by norm_num, le_rfl⟩
        have lo := (le_of_mul_le_mul_right s ha); exact le_antisymm ix.2 lo
      · intro ha; have s := h 0 ⟨le_rfl, by norm_num⟩; by_contra ne
        nlinarith only [s, mul_neg_of_pos_of_neg (lt_of_le_of_ne ix.1 (Ne.symm ne)) ha]
    · rintro ⟨_, l, r⟩ z iz; rcases lt_trichotomy a 0 with neg|zero|pos
      · rw [r neg, zero_mul]; exact mul_nonpos_of_nonneg_of_nonpos iz.1 neg.le
      · rw [zero]; simp
      · rw [l pos]; exact mul_le_mul_of_nonneg_right iz.2 pos.le
  have rule p x y : eq p x y ↔ opt (1 + y - 3 * p) x ∧ opt (2 - x - 3 * p) y := by
    have a z : 3 * (W z y - p * z)=(1 + y - 3 * p) * z + 2 * (1 - y) := by dsimp [W, wins]; ring
    have b z : 3 * (1 - W x z - p * z)=(2 - x - 3 * p) * z + 1 - x := by dsimp [W, wins]; ring
    constructor
    · rintro ⟨ix, iy, h, j⟩; refine ⟨(linear _ x ix).1 ?_, (linear _ y iy).1 ?_⟩
      · intro z iz; nlinarith only [a z, a x, h z iz]
      · intro z iz; nlinarith only [b z, b y, j z iz]
    · rintro ⟨l, r⟩; refine ⟨l.1, r.1, ?_, ?_⟩
      · intro z iz; nlinarith only [a z, a x, (linear _ x l.1).2 l z iz]
      · intro z iz; nlinarith only [b z, b y, (linear _ y r.1).2 r z iz]
  have mid p (ip : p ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) x y : eq p x y ↔ x=2 - 3 * p ∧ y=3 * p - 1 := by
    rw [rule]; dsimp [opt, I]; constructor
    · rintro ⟨⟨⟨xn, xu⟩, xp, xm⟩,⟨⟨yn, yu⟩, yp, ym⟩⟩
      have h := ip.1; have g := ip.2; constructor <;> grind
    · rintro ⟨rfl, rfl⟩; have l := ip.1; have h := ip.2; constructor <;> grind
  have cheap p (l : p≤1 / 3) : eq p 1 1 := by rw [rule]; dsimp [opt, I]; constructor <;> grind
  have costly p (l : 2 / 3≤p) : eq p 0 0 := by rw [rule]; dsimp [opt, I]; constructor <;> grind
  have priceMid p (l : 1 / 3≤p) (h : p<2 / 3) : G p=p := by dsimp only [G]; split_ifs <;> linarith
  have strict p (_ : 0≤p) : G p<2 / 3 := by dsimp [G]; split_ifs <;> linarith
  refine ⟨?_, mid,⟨?_, ?_⟩, strict, ?_⟩
  · intro p pn; rcases lt_trichotomy p (1 / 3) with l|e|r
    · have g : G p=2 * p := by dsimp only [G]; split_ifs <;> grind
      refine ⟨⟨1, 1, cheap _ l.le, by rw [g]; ring⟩, ?_⟩
      rintro _ ⟨x, y, ok, rfl⟩; obtain ⟨a, b⟩ := (rule ..).1 ok
      have xx := a.2.1 (by linarith [b.1.1]); have yy := b.2.1 (by linarith [a.1.2])
      rw [xx, yy, g]; ring_nf; rfl
    · subst p; have g : G (1 / 3)=1 / 3 := by norm_num [G]
      have eq0 : eq (1 / 3) 1 0 := by rw [rule]; dsimp [opt, I]; norm_num
      refine ⟨⟨1, 0, eq0, by rw [g]; ring⟩, ?_⟩; rintro _ ⟨x, y, ok, rfl⟩
      obtain ⟨a, b⟩ := (rule ..).1 ok; by_cases hi : x=1
      · rw [g, hi]; linarith [b.1.1]
      · have yy := b.2.1 (by linarith [lt_of_le_of_ne a.1.2 hi]); have xx := a.2.1 (by linarith)
        exact False.elim (hi xx)
    · rcases lt_or_ge p (2 / 3) with inside|expensive
      · have ip : p ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := ⟨r, inside⟩
        have g : G p=p := priceMid _ r.le inside
        refine ⟨⟨_, _, (mid p ip ..).2 ⟨rfl, rfl⟩, by rw [g]; ring⟩, ?_⟩
        rintro _ ⟨x, y, ok, rfl⟩; obtain ⟨rfl, rfl⟩ := (mid p ip x y).1 ok; rw [g]; ring_nf; rfl
      · have g : G p=0 := by dsimp only [G]; split_ifs <;> linarith
        exact ⟨⟨0, 0, costly p expensive, by simp [g]⟩, fun a ⟨x, y, h, e⟩ => by
          rw [e, g]; exact mul_nonneg pn (add_nonneg h.1.1 h.2.1.1)⟩
  · rintro _ ⟨p, pn, rfl⟩; exact (strict p pn).le
  · intro z upper; by_contra! low; let p := (max z (1 / 3) + 2 / 3) / 2
    have ip : p ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
      dsimp [p]; simp only [max_def]; split_ifs <;> constructor <;> linarith
    have gt : z<p := by
      dsimp [p]; simp only [max_def]; split_ifs <;> linarith
    have e : G p=p := priceMid _ ip.1.le ip.2
    have bad := upper (show G p ∈ _ from ⟨p, by linarith [ip.1], rfl⟩); linarith
  · intro e he; have l : 1 / 3 - e / 2<1 / 3 := by linarith [he.1]
    have r : 2 / 3 - e ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := ⟨by linarith [he.2], by linarith [he.1]⟩
    refine ⟨?_, ?_, cheap _ l.le, (mid _ r ..).2 ⟨by ring, by ring⟩, ?_, ?_⟩
    · dsimp only [G]; split_ifs; linarith
    · exact priceMid _ r.1.le r.2
    · norm_num [W, wins]
    · dsimp [W, wins]; ring

end MathlibExt.GameTheory.BiasedPriorityPass
