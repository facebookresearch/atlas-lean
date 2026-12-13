/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Sharing a rotating duty with transition costs -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.HandoverCostRotation

/-- **Continuation burdens for the two roles of a shared duty.** At each date the
holder bears one unit of effort. With probability $p$ the two roles swap next date;
both incur administrative cost $h$ at the current date if a swap occurs. Future
burdens are discounted by $d$. The two equations require the announced burdens
$x,y$ for the current holder and partner to include both possible continuations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, discusses random
choices. The repeated duty and role transitions are defined here. -/
def accounts (d h p x y : ℝ) :=
  x=1 + h * p + d * ((1 - p) * x + p * y) ∧ y=h * p + d * (p * x + (1 - p) * y)

/-- **An interior duty rotation can uniquely minimize the participation budget.**
Fix a discount $0<d<1$ and any target swap probability $0<q<1$. With common swap
cost $h=d(1-d)/(1-d+2dq)²$, every roster probability has unique continuation burdens.
The least bound acceptable in both roles is the holder's burden at $q$. Exactly that
randomized roster can operate at this bound: never handing over and compulsory
alternation both require strictly more, even when the initial holder is chosen freely.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the random
choice setting. The burdens and strict advantage of interior rotation are derived here. -/
theorem rotation (d q : ℝ) (discount : d ∈ Set.Ioo 0 1) (target : q ∈ Set.Ioo 0 1) :
    let k := 1 - d; let g := fun p : ℝ => k + 2 * d * p
    let h := d * k / (g q) ^ 2
    let X := fun p : ℝ => (1 + 2 * h * p) / (2 * k) + 1 / (2 * g p)
    let Y := fun p : ℝ => (1 + 2 * h * p) / (2 * k) - 1 / (2 * g p)
    let I := Set.Icc (0 : ℝ) 1
    let fits := fun p B => p ∈ I ∧ ∃ x y, accounts d h p x y ∧ x≤B ∧ y≤B
    (∀ p ∈ I,∀ x y, accounts d h p x y ↔ x=X p ∧ y=Y p) ∧
      (∀ B, (∃ p, fits p B) ↔ X q≤B) ∧ (∀ p, fits p (X q) ↔ p=q) := by
  intro k g h X Y I fits; have dp := discount.1; have kp : 0<k := sub_pos.mpr discount.2
  have iq : q ∈ I := ⟨target.1.le, target.2.le⟩
  have gp p (hp : p ∈ I) : 0<g p := by dsimp [g]; nlinarith only [kp, mul_nonneg dp.le hp.1]
  have solve p (ip : p ∈ I) x y : accounts d h p x y ↔ x=X p ∧ y=Y p := by
    have h1 : (0 : ℝ)<2 * k := by positivity
    have h2 : (0 : ℝ)<2 * g p := by have t := gp p ip; positivity
    have a := div_mul_cancel₀ (1 + 2 * h * p) h1.ne'; have b := div_mul_cancel₀ (1 : ℝ) h2.ne'
    have s : (X p + Y p) * k=1 + 2 * h * p := by dsimp [X, Y]; linarith only [a]
    have t : (X p - Y p) * g p=1 := by dsimp [X, Y]; linarith only [b]
    constructor
    · rintro ⟨one, two⟩
      have sums : x + y=X p + Y p := by
        apply mul_right_cancel₀ kp.ne'; dsimp [k] at s ⊢; nlinarith only [one, two, s]
      have dif : x - y=X p - Y p := by
        apply mul_right_cancel₀ (gp p ip).ne'; dsimp [g, k] at t ⊢; nlinarith only [one, two, t]
      exact ⟨by linarith only [sums, dif], by linarith only [sums, dif]⟩
    · rintro ⟨rfl, rfl⟩; dsimp [g, k] at s t; constructor <;> nlinarith only [s, t]
  have order p (ip : p ∈ I) : Y p≤X p := by
    dsimp [Y, X]; have v := one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ)<2) (gp p ip)); linarith
  have gap p (ip : p ∈ I) : X p - X q=2 * d ^ 2 * (p - q) ^ 2 / ((g q) ^ 2 * g p) := by
    have pg := (gp p ip).ne'; have qg := (gp q iq).ne'
    dsimp only [X, h]; field_simp [pg, qg, kp.ne']; dsimp only [g]; ring
  have more p (ip : p ∈ I) (ne : p≠q) : X q<X p := by
    apply sub_pos.mp; rw [gap _ ip]; have sq := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    have pos := gp p ip; have pos' := gp q iq; positivity
  have test p B : fits p B ↔ p ∈ I ∧ X p≤B := by
    constructor
    · rintro ⟨ip, x, y, yes, xx, _⟩; obtain ⟨rfl, rfl⟩ := (solve p ip x y).1 yes; exact ⟨ip, xx⟩
    · rintro ⟨ip, xx⟩
      exact ⟨ip, X p, Y p, (solve p ip _ _).2 ⟨rfl, rfl⟩, xx, (order _ ip).trans xx⟩
  refine ⟨solve, fun B => ⟨?_, fun hB => ⟨q, (test _ _).2 ⟨iq, hB⟩⟩⟩, ?_⟩
  · rintro ⟨p, ok⟩; obtain ⟨ip, ub⟩ := (test _ _).1 ok; by_cases eq : p=q
    · rwa [eq] at ub
    · exact (more _ ip eq).le.trans ub
  · intro p; rw [test]; constructor
    · rintro ⟨ip, hp⟩; by_contra ne; exact (more p ip ne).not_ge hp
    · rintro rfl; exact ⟨iq, le_rfl⟩

end MathlibExt.GameTheory.HandoverCostRotation
