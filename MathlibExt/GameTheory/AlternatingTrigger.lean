/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Discounted incentive tests on an alternating public path -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AlternatingTrigger

/-- **Discounted values on the alternating path.** The first player alternates cooperation
and defection, while the second always cooperates. The two successive payoff vectors are
$(6,6)$ and $(8,0)$. With $0≤d<1$, normalize by $1-d$. The first Boolean selects the row
player when true, and the second selects the mutual-cooperation phase when true.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 6.4.6, p. 131, gives the alternating
path and its average payoffs. The discounted phase values used below are computed here. -/
def pathValue (d : ℝ) (row coopPhase : Bool) : ℝ :=
  if row then (if coopPhase then 6 + 8 * d else 8 + 6 * d) / (1 + d)
  else (if coopPhase then 6 else 6 * d) / (1 + d)

/-- **First-change gain under public punishment.** On the disclosed alternating path, flip
one prescribed action after $n$ compliant steps. For row, flipping gives stage payoff eight
in the mutual phase and six otherwise. For column it gives eight or two respectively. Thereafter
the opponent defects forever, so a deviator's best normalized continuation is two (obtained by
defecting), and any smaller continuation payoff is no better. Compare at the deviation date
and then discount that difference back $n$ steps.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 6.4.6, p. 131, discusses average-payoff
incentives. This public reversion rule and its discounted deviation gain are defined here. -/
def changeGain (d : ℝ) (row coopPhase : Bool) (n : ℕ) (z : ℝ) :=
  let now : ℝ := if coopPhase then 8 else if row then 6 else 2
  d ^ n * ((1 - d) * now + d * z - pathValue d row coopPhase)

/-- **Two phase equations pin down the continuation values.** For each player and a discount
factor $0≤d<1$, there is exactly one pair of normalized payoffs satisfying the two Bellman
equations on the compliant cycle. At a given phase, its value is its discounted immediate
reward plus the next phase's continuation. The equations characterize the alternating stream
without assigning the long-run average to both phases at a finite discount.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 6.4.6, p. 131, specifies both stage payoff
vectors and average payoffs. The discounted two-phase equations and uniqueness are proved here. -/
theorem phase_values (d : ℝ) (hd : 0 ≤ d) (h1 : d < 1) (row : Bool) (x y : ℝ) :
    (x=(1 - d) * 6 + d * y ∧ y=(1 - d) * (if row then 8 else 0) + d * x) ↔
      x=pathValue d row true ∧ y=pathValue d row false := by
  have den : 1 + d ≠ 0 := by linarith
  have prod : 0 < (1 - d) * (1 + d) := mul_pos (by linarith) (by linarith)
  constructor
  · rintro ⟨a, b⟩; cases row <;> simp only [Bool.false_eq_true,↓reduceIte, pathValue] at *
    all_goals constructor <;> apply (eq_div_iff den).2
    all_goals first
      | apply (mul_left_cancel₀ (show 1 - d ≠ 0 by linarith)); linear_combination a + d * b
      | apply (mul_left_cancel₀ (show 1 - d ≠ 0 by linarith)); linear_combination b + d * a
  · rintro ⟨rfl, rfl⟩; cases row <;> simp only [pathValue, Bool.false_eq_true,↓reduceIte] <;>
      constructor <;> field_simp <;> ring

/-- **Sharp discount cutoff for the alternating trigger.** For $0≤d<1$, no first deviation
from either phase, by either player, at any date, with punishment continuation at most two,
has positive gain exactly when $d≥(1+\sqrt{13})/6$. The binding test is column's deviation
when both are prescribed cooperation. At equality column is indifferent there; below it the
immediate deviation followed by permanent defection pays strictly more.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 6.4.6, p. 131, concerns average payoffs.
The exact cutoff and binding deviation for the discounted public trigger are proved here. -/
theorem cutoff (d : ℝ) (hd : 0 ≤ d) (h1 : d < 1) :
    let c := (1 + Real.sqrt 13) / 6
    ((∀ row coopPhase n z, z ≤ 2 → changeGain d row coopPhase n z ≤ 0) ↔ c ≤ d) ∧
    (changeGain d false true 0 2 ≤ 0 ↔ c ≤ d) ∧ (changeGain d false true 0 2=0 ↔ d=c) := by
  intro c
  have den : 0 < 1 + d := by linarith
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have rt := Real.sqrt_nonneg (13 : ℝ)
  have rbig : 3 < Real.sqrt 13 := by nlinarith
  have root : 3 * c ^ 2 - c - 1=0 := by dsimp [c]; nlinarith
  have pos : 0 < 3 * (d + c) - 1 := by dsimp [c]; linarith
  have poly : 3 * d ^ 2 - d - 1 = (d - c) * (3 * (d + c) - 1) := by nlinarith
  have e : changeGain d false true 0 2 * (1 + d) = -2 * (3 * d ^ 2 - d - 1) := by
    simp [changeGain, pathValue]; field_simp; ring
  have weak : changeGain d false true 0 2 ≤ 0 ↔ c ≤ d := by
    constructor
    · intro h; by_contra! bad
      nlinarith only [e, poly, mul_nonpos_of_nonpos_of_nonneg h den.le,
        mul_neg_of_neg_of_pos (sub_neg.mpr bad) pos]
    · intro h; by_contra! bad
      nlinarith only [e, poly, mul_pos bad den, mul_nonneg (sub_nonneg.mpr h) pos.le]
  refine ⟨⟨fun h => weak.1 (h false true 0 2 le_rfl), ?_⟩, weak, ?_⟩
  · intro ok row coopPhase n z hz
    have low : 1 / 2 ≤ d := by dsimp [c] at ok; linarith
    have pol : 0 ≤ 3 * d ^ 2 - d - 1 := poly ▸ mul_nonneg (sub_nonneg.mpr ok) pos.le
    have dz := mul_le_mul_of_nonneg_left hz hd
    unfold changeGain; apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hd n)
    cases row <;> cases coopPhase <;> dsimp [pathValue] <;> apply sub_nonpos.mpr <;>
      apply (le_div_iff₀ den).2 <;> nlinarith [mul_le_mul_of_nonneg_right dz den.le]
  · constructor
    · intro z; rw [z, zero_mul] at e; have k : (d - c) * (3 * (d + c) - 1)=0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right pos.ne')
    · intro same; have k : changeGain d false true 0 2 * (1 + d)=0 := by rw [e, same]; linarith
      exact (mul_eq_zero.mp k).resolve_right den.ne'

end MathlibExt.GameTheory.AlternatingTrigger
