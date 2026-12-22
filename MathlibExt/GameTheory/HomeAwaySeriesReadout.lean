/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Identifying court-specific win rates from mirrored three-game series -/

@[expose] public section
namespace MathlibExt.GameTheory.HomeAwaySeriesReadout

/-- **Win probability with the opening court used again in a deciding game.** The first
and third games each have win probability $a$; the middle game has probability $b$.
Game results are independent and the series stops on the second win of either side.
A win in the first two games settles the series only if both were won; a split leaves
a third game to decide it. The mirrored schedule interchanges $a$ and $b$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 9.1.2, p. 172, uses a team's win
probability as its payoff. The three-game format and venue-specific account are defined here. -/
def series (a b : ℝ) := a * b + (a * (1 - b) + (1 - a) * b) * a

/-- **A deciding-game frequency separates the two court-specific win rates.** Let $U,V$
be the first team's series win probabilities in mirrored schedules and $d$ the probability
the first two games split. For $0<d≤1$ put $s=(U+V+d)/(1+d)$ and $h=(U-V)/d$.
The only possible rates are $a=(s+h)/2$, $b=(s-h)/2$. These observations are feasible
exactly when both rates belong to $[0,1]$ and $s^2-h^2=2(s-d)$. For $d=0$ the only
feasible triples have $U=V=0$ or $U=V=1$, and the two rates both equal that common
value. The test allows certainty at just one venue and a deciding game with probability one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 9.1.2, p. 172, concerns win
probabilities. The mirrored-series inverse and feasibility test are derived here. -/
theorem recover (U V d : ℝ) (readout : d ∈ Set.Icc 0 1) :
    let I := Set.Icc (0 : ℝ) 1; let s := (U + V + d) / (1 + d); let h := (U - V) / d
    let a := (s + h) / 2; let b := (s - h) / 2
    let fits := fun x y => x ∈ I ∧ y ∈ I ∧ U=series x y ∧ V=series y x ∧
      d=x * (1 - y) + (1 - x) * y
    (0 < d → (∀ x y, fits x y ↔ x=a ∧ y=b ∧ a ∈ I ∧ b ∈ I ∧ s ^ 2 - h ^ 2=2 * (s - d)) ∧
      ((∃ x y, fits x y) ↔ a ∈ I ∧ b ∈ I ∧ s ^ 2 - h ^ 2=2 * (s - d))) ∧
      (d=0 → ∀ x y, fits x y ↔ U=V ∧ x=U ∧ y=U ∧ (U=0 ∨ U=1)) := by
  intro I s h a b fits
  have pos : 0 < 1 + d := by linarith [readout.1]
  have sc : s * (1 + d)=U + V + d := div_mul_cancel₀ _ pos.ne'
  have sums x y (split : d=x * (1 - y) + (1 - x) * y) :
      series x y + series y x=(x + y) * (1 + d) - d ∧ series x y - series y x=(x - y) * d := by
    rw [split]; dsimp [series]; constructor <;> ring
  constructor
  · intro dp; have hc : h * d=U - V := div_mul_cancel₀ _ dp.ne'
    have eqv x y : fits x y ↔ x=a ∧ y=b ∧ a ∈ I ∧ b ∈ I ∧ s ^ 2 - h ^ 2=2 * (s - d) := by
      constructor
      · rintro ⟨xi, yi, ux, vy, split⟩; obtain ⟨z, w⟩ := sums x y split
        rw [← ux,← vy] at z w
        have sp : s=x + y := by apply mul_right_cancel₀ pos.ne'; linarith only [sc, z]
        have hp : h=x - y := by apply mul_right_cancel₀ dp.ne'; linarith only [hc, w]
        have ax : a=x := by dsimp [a]; rw [sp, hp]; ring
        have byy : b=y := by dsimp [b]; rw [sp, hp]; ring
        rw [ax, byy, sp, hp]; exact ⟨rfl, rfl, xi, yi, by linarith only [split]⟩
      · rintro ⟨rfl, rfl, ai, bi, law⟩
        have split : d=a * (1 - b) + (1 - a) * b := by dsimp [a, b]; linarith only [law]
        obtain ⟨z, w⟩ := sums a b split; rw [show a + b=s by dsimp [a, b]; ring] at z
        rw [show a - b=h by dsimp [a, b]; ring] at w
        exact ⟨ai, bi, by linarith only [sc, hc, z, w], by linarith only [sc, hc, z, w], split⟩
    exact ⟨eqv,⟨fun ⟨x, y, f⟩ => ((eqv _ _).1 f).2.2,
      fun box => ⟨a, b, (eqv _ _).2 ⟨rfl, rfl, box⟩⟩⟩⟩
  · intro dz x y; constructor
    · rintro ⟨xi, yi, ux, vy, split⟩
      have p := mul_nonneg xi.1 (sub_nonneg.mpr yi.2)
      have q := mul_nonneg (sub_nonneg.mpr xi.2) yi.1
      have xz := mul_eq_zero.mp (by linarith only [p, q, dz, split] : x * (1 - y)=0)
      have yz := mul_eq_zero.mp (by linarith only [p, q, dz, split] : (1 - x) * y=0)
      dsimp [series] at ux vy; rcases xz with xz|xz <;> rcases yz with yz|yz <;> grind
    · rintro ⟨rfl, rfl, rfl, z|z⟩ <;> subst_vars <;> norm_num [fits, I, series]

end MathlibExt.GameTheory.HomeAwaySeriesReadout
