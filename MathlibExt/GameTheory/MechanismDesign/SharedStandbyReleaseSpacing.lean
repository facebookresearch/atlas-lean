/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Releasing two held appointments to one standby customer -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SharedStandbyReleaseSpacing

/-- **Probability that one standby customer fills a released appointment.** Two
primary customers independently arrive uniformly in the unit interval. Keep their
places until $x$ and $1-x$, respectively, where $0≤x≤1/2$. An unused place is
offered then; at most one offer can be filled. At a call at time $t$ the standby
customer is ready with probability $t$ and still available with probability $1-t$.
With probability $w$ both calls face the same independent uniform readiness and
departure times; otherwise they get fresh independent draws. Primary arrivals are
independent of all standby draws. Subtract the overlap of the two possible fills.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, specifies independent
randomization. The two availability conventions and deadlines are defined here. -/
def fill (w x : ℝ) :=
  let y := 1 - x; let a := x * (1 - x); let b := y * (1 - y)
  (1 - x) * a + (1 - y) * b - (1 - x) * (1 - y) * (w * x * (1 - y) + (1 - w) * a * b)

/-- **Even weak persistence makes balanced release deadlines strictly inefficient.**
For a mixture weight $0≤w≤1$ the marginal availability forecasts at each call
and the total expected primary attendance stay unchanged as the dependence model
varies. Equal deadlines uniquely maximize standby fill under fresh draws. They
are optimal exactly when $w=0$. The cost of using balanced deadlines is of
quadratic order: advancing the first call by $w/16$ gains at least $w²/128$ over
balance, and no permitted pair of deadlines can gain more than $w²/48$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the independent
choice convention. The comparison with a common window is derived here. -/
theorem persistence (w : ℝ) (weight : w ∈ Set.Icc 0 1) :
    let I := Set.Icc (0 : ℝ) (1 / 2); let c : ℝ := 1 / 2
    (∀ x ∈ I, fill 0 x≤fill 0 c ∧ (fill 0 x=fill 0 c ↔ x=c)) ∧
      ((∀ x ∈ I, fill w x≤fill w c) ↔ w=0) ∧
      c - w / 16 ∈ I ∧ w ^ 2 / 128≤fill w (c - w / 16) - fill w c ∧
        ∀ x ∈ I, fill w x - fill w c≤w ^ 2 / 48 := by
  intro I c; have wn := weight.1; have wu := weight.2
  have sandwich d (dn : 0≤d) (du : d≤1 / 2) :
      w * d / 4 - 2 * d ^ 2≤fill w (c - d) - fill w c ∧
        fill w (c - d) - fill w c≤w * d / 4 - 3 * d ^ 2 / 4 := by
    let b := 1 / 4 - d ^ 2
    have bn : 0≤b := by
      dsimp [b]; nlinarith only [mul_nonneg (sub_nonneg.mpr du) (show 0≤1 / 2 + d by linarith)]
    have bu : b≤1 / 4 := by dsimp [b]; nlinarith only [sq_nonneg d]
    let fresh := -(d ^ 2) * (1 - (1 / 16 + b / 4 + b ^ 2))
    let shared := d / 4 - d ^ 2 * (1 + d - d ^ 2)
    have form : fill w (c - d) - fill w c=(1 - w) * fresh + w * shared := by
      dsimp [fill, c, fresh, shared, b]; ring
    have band : 0≤1 / 16 + b / 4 + b ^ 2 ∧ 1 / 16 + b / 4 + b ^ 2≤1 / 4 := by
      refine ⟨by positivity, ?_⟩; nlinarith only [bu, mul_self_le_mul_self bn bu]
    have fb : -2 * d ^ 2≤fresh ∧ fresh≤ -(3 * d ^ 2 / 4) := by
      dsimp [fresh]; constructor
      · nlinarith only [sq_nonneg d, mul_nonneg (sq_nonneg d) band.1]
      · nlinarith only [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr band.2)]
    have sb : d / 4 - 2 * d ^ 2≤shared ∧ shared≤d / 4 - 3 * d ^ 2 / 4 := by
      dsimp [shared]; constructor
      · nlinarith only [mul_nonneg (sq_nonneg d) (show 0≤1 - d + d ^ 2 by nlinarith [sq_nonneg d])]
      · nlinarith only [mul_nonneg (sq_nonneg d) (show 0≤1 / 4 + d - d ^ 2 by
          dsimp [b] at bn; linarith)]
    rw [form]; constructor
    · nlinarith only [mul_le_mul_of_nonneg_left fb.1 (sub_nonneg.mpr wu),
        mul_le_mul_of_nonneg_left sb.1 wn]
    · nlinarith only [mul_le_mul_of_nonneg_left fb.2 (sub_nonneg.mpr wu),
        mul_le_mul_of_nonneg_left sb.2 wn]
  have fresh x (hx : x ∈ I) : fill 0 x≤fill 0 c ∧ (fill 0 x=fill 0 c ↔ x=c) := by
    let b := x * (1 - x); have bn : 0≤b := mul_nonneg hx.1 (by linarith [hx.2])
    have e : 1 / 4 - b=(x - c) ^ 2 := by dsimp [b, c]; ring
    have bu : b≤1 / 4 := by nlinarith only [e, sq_nonneg (x - c)]
    have cp : 0<1 - (1 / 16 + b / 4 + b ^ 2) := by nlinarith only [bu, mul_self_le_mul_self bn bu]
    have loss : fill 0 c - fill 0 x=(x - c) ^ 2 * (1 - (1 / 16 + b / 4 + b ^ 2)) := by
      dsimp [fill, b, c]; ring
    refine ⟨by nlinarith only [loss, mul_nonneg (sq_nonneg (x - c)) cp.le], ?_, ?_⟩
    · intro eq; by_contra ne
      nlinarith only [loss, eq, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) cp]
    · rintro rfl; rfl
  have fi : c - w / 16 ∈ I := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have gain := (sandwich (w / 16) (by linarith) (by linarith)).1
  have low : w ^ 2 / 128≤fill w (c - w / 16) - fill w c := by linarith only [gain]
  refine ⟨fresh,⟨?_, ?_⟩, fi, low, ?_⟩
  · intro all; by_contra ne; nlinarith only [low, all _ fi, sq_pos_of_ne_zero ne]
  · rintro rfl; exact fun x hx => (fresh _ hx).1
  · intro x hx
    have e := (sandwich (c - x) (by dsimp [c]; linarith [hx.2]) (by dsimp [c]; linarith [hx.1])).2
    rw [sub_sub_cancel] at e; apply le_trans e
    have form : w ^ 2 / 48 - (w * (c - x) / 4 - 3 * (c - x) ^ 2 / 4)=
        (w - 6 * (c - x)) ^ 2 / 48 := by ring
    linarith only [form, div_nonneg (sq_nonneg (w - 6 * (c - x))) (by norm_num : (0 : ℝ)≤48)]

end MathlibExt.GameTheory.SharedStandbyReleaseSpacing
