/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Sequential appeal rights for two sides of a binary award -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BilateralReviewReplay

/-- **Probability of retaining a binary award after two appeal opportunities.** Each
fresh ruling favors the first party with probability $p$. The current loser uses
its opportunity with probability $a$; appeals and rulings use independent draws.
Each party is called exactly once, even if it currently wins and must pass. With
$w$ the probability of calling the first party first, record the final chance of
its victory. Winning the original ruling does not exclude a later reversal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives independent
randomization. The order of calls and the appeal rule are specified here. -/
def award (p a w : ℝ) :=
  let first := fun x => x + (1 - x) * a * p; let second := fun x => x * (1 - a * (1 - p))
  w * second (first p) + (1 - w) * first (second p)

/-- **Neutral appeal priority and recovery of the uncensored ruling rate.**
Assume $0<p<1$ and $0<a≤1$, with the same appeal propensity for either party. The
only priority lottery preserving the original award rate calls the first party
first with probability $p$. The two deterministic priority rates together identify
both $p$ and $a$, even without observing original rulings or which calls were used.
For fixed $a$, calling the first party first depresses its final winning rate most
at $p=1/3$, by $4a²/27$. The neutral priority lottery still produces a strictly
positive chance of reversal on the very first call.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the choice
convention. The appeal-order comparison and identification are derived here. -/
theorem appeals (p a : ℝ) (pr : p ∈ Set.Ioo 0 1) (act : a ∈ Set.Ioc 0 1) :
    let L := award p a 1; let H := award p a 0
    (∀ w : ℝ, award p a w=p ↔ w=p) ∧ 0<p * ((1 - p) * a * p) + (1 - p) * (p * a * (1 - p)) ∧
      p=H / (1 + H - L) ∧ (∀ q b, q ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioc (0 : ℝ) 1 →
        (award q b 1=L ∧ award q b 0=H ↔ q=p ∧ b=a)) ∧
      p - L≤4 * a ^ 2 / 27 ∧ (p - L=4 * a ^ 2 / 27 ↔ p=1 / 3) ∧ 0≤L ∧ H≤1 := by
  intro L H
  let gap := fun q b : ℝ => b ^ 2 * q * (1 - q)
  have form q b w : award q b w=q + (q - w) * gap q b := by dsimp [award, gap]; ring
  have pos : 0<gap p a := mul_pos (mul_pos (sq_pos_of_pos act.1) pr.1) (sub_pos.mpr pr.2)
  have one : L=p + (p - 1) * gap p a := form ..
  have two : H=p + p * gap p a := by dsimp [H]; rw [form, sub_zero]
  have size : H - L=gap p a := by linarith only [one, two]
  have denom : 1 + H - L≠0 := by linarith only [pos, size]
  have frac : p=H / (1 + H - L) :=
    (eq_div_iff denom).2 (by nlinarith only [congrArg (p*·) size, two])
  have lose : p - L=a ^ 2 * p * (1 - p) ^ 2 := by dsimp [gap] at one; nlinarith only [one]
  have diff : 4 * a ^ 2 / 27 - (p - L)=a ^ 2 * (p - 1 / 3) ^ 2 * (4 / 3 - p) := by rw [lose]; ring
  have cp : 0<4 / 3 - p := by linarith [pr.2]
  refine ⟨?_, by positivity [pr.1, act.1, sub_pos.mpr pr.2], frac, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; rw [form]; constructor
    · intro e; have z : (p - w) * gap p a=0 := by linarith only [e]
      linarith only [(mul_eq_zero.mp z).resolve_right pos.ne']
    · rintro rfl; ring
  · intro q b pq ba; constructor
    · rintro ⟨low, high⟩
      rw [form] at low high; rw [sub_zero] at high
      have g : gap q b=H - L := by linarith only [low, high]
      have eq : q=H / (1 + H - L) :=
        (eq_div_iff denom).2 (by nlinarith only [congrArg (q*·) g, high])
      have qp := eq.trans frac.symm; rw [qp, size] at g
      have e : b ^ 2=a ^ 2 := by
        change b ^ 2 * p * (1 - p)=a ^ 2 * p * (1 - p) at g
        exact mul_right_cancel₀ pr.1.ne' (mul_right_cancel₀ (sub_ne_zero.mpr pr.2.ne') g)
      exact ⟨qp, (sq_eq_sq₀ ba.1.le act.1.le).1 e⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · nlinarith only [diff, mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg (p - 1 / 3))) cp.le]
  · constructor
    · intro e; by_contra ne; nlinarith only [e, diff, mul_pos (mul_pos (sq_pos_of_pos act.1)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) cp]
    · intro e; rw [lose, e]; ring
  · have up := mul_le_mul_of_nonneg_right act.2 (sub_nonneg.mpr pr.2.le)
    change 0≤award p a 1; simp only [award, one_mul, sub_self, zero_mul, add_zero]
    apply mul_nonneg (by positivity [pr.1, act.1, sub_pos.mpr pr.2]) (by linarith [pr.1])
  · have up := mul_le_mul_of_nonneg_right act.2 pr.1.le
    let x := p * (1 - a * (1 - p)); have xp : x≤1 := by
      dsimp [x]; nlinarith only [pr.2, mul_nonneg (mul_nonneg pr.1.le act.1.le)
        (sub_nonneg.mpr pr.2.le)]
    change award p a 0≤1; simp only [award, zero_mul, sub_zero, one_mul, zero_add]
    change x + (1 - x) * a * p≤1; nlinarith only [mul_nonneg (sub_nonneg.mpr xp)
      (show 0≤1 - a * p by linarith [pr.2])]

end MathlibExt.GameTheory.BilateralReviewReplay
