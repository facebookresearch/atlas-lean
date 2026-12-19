/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Effort before a noisy playoff report -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NoisyPlayoffFeedback

/-- **Probability of winning two out of three trials using one report.** A budget
of $3q≤1/2$ buys independent success chances. Spend $x$ on the first trial, leaving
$b=3q-x$. An independent error flips the report of that first result with probability
$e$. After a positive report the two remaining chances are $y,b-y$; after a negative
report they are $z,b-z$. The total budget must hold on each path. Nothing about
the second trial is revealed before the third chance is chosen.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the random
choice setting. The three trials and their feedback are defined here. -/
def win (q e x y z : ℝ) :=
  let b := 3 * q - x; let p := y * (b - y); let n := z * (b - z)
  x * ((1 - e) * (b - p) + e * (b - n)) + (1 - x) * (e * p + (1 - e) * n)

/-- **A noisy report worthless at the old optimum makes front-loading worthwhile.**
With $0<q≤1/6$, any plan fixed before the trials is uniquely best at three equal
chances $q$. With a perfectly accurate first report, the best opening remains $q$,
but conditioning the two later chances raises success from $3q²-2q³$ to $3q²-q³$.
At independent flip probability $q$, every adaptive plan opening at or below $q$
still earns at most the open-loop optimum, while an explicit larger opening and
signal-contingent continuation beat it strictly. The comparison is against every
legal allocation, not just against the equal split after both reports.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes randomized
choices. The information and investment comparison is established here. -/
theorem feedback (q : ℝ) (pos : 0 < q) (small : q ≤ 1 / 6) :
    let b := fun x : ℝ => 3 * q - x
    let ok := fun x y z : ℝ => x ∈ Set.Icc 0 (3 * q) ∧ y ∈ Set.Icc 0 (b x) ∧ z ∈ Set.Icc 0 (b x)
    let S := 3 * q ^ 2 - 2 * q ^ 3; let F := 3 * q ^ 2 - q ^ 3
    let X := q + q ^ 2 / 2
    (∀ x y, ok x y y → win q 0 x y y≤S ∧ (win q 0 x y y=S ↔ x=q ∧ y=q)) ∧
      (∀ x y z, ok x y z → win q 0 x y z≤F ∧ (win q 0 x y z=F → x=q)) ∧
      ok q 0 q ∧ win q 0 q 0 q=F ∧ S<F ∧
        (∀ x y z, ok x y z → x≤q → win q q x y z≤S) ∧
          ok X 0 (b X / 2) ∧ S<win q q X 0 (b X / 2) := by
  intro b ok S F X
  have expand e x y z : win q e x y z=
      x * b x + (e - x) * y * (b x - y) + (1 - e - x) * z * (b x - z) := by
    dsimp [win, b]; ring
  have sq x y : (b x) ^ 2 / 4 - y * (b x - y)=(y - b x / 2) ^ 2 := by ring
  have static x : S - (x * b x + (1 - 2 * x) * (b x) ^ 2 / 4)=
      (x - q) ^ 2 * (3 + 2 * x - 8 * q) / 4 := by
    dsimp [S, b]; ring
  have perfect x : F - (x * b x + (1 - x) * (b x) ^ 2 / 4)=
      (x - q) ^ 2 * (3 + x - 4 * q) / 4 := by
    dsimp [F, b]; ring
  have cap : X≤3 * q := by
    dsimp [X]; nlinarith only [mul_nonneg pos.le (show 0≤1 - q by linarith), pos]
  have bx : 0≤b X := sub_nonneg.mpr cap
  refine ⟨?_, ?_,⟨⟨pos.le, by linarith⟩,⟨le_rfl, by dsimp [b]; linarith⟩,
    ⟨pos.le, by dsimp [b]; linarith⟩⟩, by dsimp [win, F]; ring,
    by dsimp [F, S]; nlinarith only [pow_pos pos 3],
    ?_,⟨⟨by dsimp [X]; positivity, cap⟩,⟨le_rfl, bx⟩,⟨by linarith, by linarith⟩⟩, ?_⟩
  · intro x y valid; have x0 := valid.1.1; have xc := valid.1.2
    have p : 0<3 + 2 * x - 8 * q := by linarith
    have n : 0≤1 - 2 * x := by linarith
    have gap : S - win q 0 x y y=
        (x - q) ^ 2 * (3 + 2 * x - 8 * q) / 4 + (1 - 2 * x) * (y - b x / 2) ^ 2 := by
      rw [expand]; nlinarith only [static x, congrArg (fun t => (1 - 2 * x) * t) (sq x y)]
    have h := mul_nonneg n (sq_nonneg (y - b x / 2))
    refine ⟨by nlinarith only [gap, h, mul_nonneg (sq_nonneg (x - q)) p.le], ?_, ?_⟩
    · intro e; have xx : x=q := by
        by_contra ne; nlinarith only [gap, e, h, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) p]
      subst x; refine ⟨rfl, ?_⟩; by_contra ne; dsimp [b] at gap
      nlinarith only [gap, e, mul_pos (show 0<1 - 2 * q by linarith)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro ⟨rfl, rfl⟩; dsimp [S, win]; ring
  · intro x y z valid; have x0 := valid.1.1; have xc := valid.1.2
    have charge := mul_nonneg (mul_nonneg x0 valid.2.1.1) (sub_nonneg.mpr valid.2.1.2)
    have dz := mul_nonneg (show 0≤1 - x by linarith) (sq_nonneg (z - b x / 2))
    have coef : 0<3 + x - 4 * q := by linarith
    rw [expand]; have h := congrArg (fun v => (1 - x) * v) (sq x z)
    refine ⟨by nlinarith only [h, charge, dz, perfect x,
      mul_nonneg (sq_nonneg (x - q)) coef.le], ?_⟩
    intro tie; by_contra ne
    nlinarith only [h, charge, dz, perfect x, tie,
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) coef]
  · intro x y z valid low; have x0 := valid.1.1
    rw [expand]; have yb := mul_nonneg (sub_nonneg.mpr low) (sq_nonneg (y - b x / 2))
    have zb := mul_nonneg (show 0≤1 - q - x by linarith) (sq_nonneg (z - b x / 2))
    nlinarith only [yb, zb, static x, congrArg (fun v => (q - x) * v) (sq x y),
      congrArg (fun v => (1 - q - x) * v) (sq x z),
      mul_nonneg (sq_nonneg (x - q)) (show 0≤3 + 2 * x - 8 * q by linarith)]
  · have gain : win q q X 0 (b X / 2) - S=q ^ 4 * (10 + 4 * q - q ^ 2) / 32 := by
      dsimp [win, X, b, S]; ring
    apply sub_pos.mp; rw [gain]; apply div_pos _ (by norm_num); apply mul_pos (pow_pos pos 4)
    nlinarith only [mul_nonneg pos.le (show 0≤1 - q by linarith), pos]

end MathlibExt.GameTheory.NoisyPlayoffFeedback
