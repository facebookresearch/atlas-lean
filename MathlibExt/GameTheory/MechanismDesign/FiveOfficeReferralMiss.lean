/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Five neighboring offices sharing referral commissions -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FiveOfficeReferralMiss

/-- **Acceptable effort accuracy at one office with two referral links.** Each
unit of effort earns both incident link rates. With effort cost half its square
and nonnegative rates, the office's unique best effort is their sum. This response
is taken as input. A target is met within a tolerance when that response differs
from it by at most the tolerance in either direction.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
payoffs. The shared commission model and its accuracy criterion are specified here. -/
def fits (a b target err : ℝ) := |a + b - target| ≤ err

/-- **One forbidden negative rate has a unique best replacement on a five-office ring.**
Describe the five office targets as consecutive pair sums of the signed link rates
$(-d,b,c,f,g)$ around a ring, including the closing pair. Assume $d>0$, $b,g≥d$
and $c,f≥0$. Actual rates must be nonnegative and the same link earns the same rate
at both ends. A uniform effort tolerance can be met exactly when it is at least
$2d/5$. At that accuracy the first link must be unpaid, each immediate neighboring
rate drops by $3d/5$, and each of the two remaining rates rises by $d/5$. No other
schedule attains the bound; simply truncating the negative rate is not optimal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
choices. The sharp joint miss and its implementing rates are derived here. -/
theorem best (d b c f g : ℝ) (positive : 0 < d) (slack : d ≤ b ∧ 0 ≤ c ∧ 0 ≤ f ∧ d ≤ g) :
    let ok := fun x y z u v e : ℝ => 0≤x ∧ 0≤y ∧ 0≤z ∧ 0≤u ∧ 0≤v ∧
      fits x y (b - d) e ∧ fits y z (b + c) e ∧ fits z u (c + f) e ∧ fits u v (f + g) e ∧
      fits v x (g - d) e
    (∀ e, (∃ x y z u v, ok x y z u v e) ↔ 2 * d / 5≤e) ∧
      ∀ x y z u v, ok x y z u v (2 * d / 5) ↔
        x=0 ∧ y=b - 3 * d / 5 ∧ z=c + d / 5 ∧ u=f + d / 5 ∧ v=g - 3 * d / 5 := by
  intro ok
  have witness e (h : 2 * d / 5≤e) :
      ok 0 (b - 3 * d / 5) (c + d / 5) (f + d / 5) (g - 3 * d / 5) e := by
    dsimp [ok, fits]; simp only [abs_le]
    obtain ⟨hb, hc, hf, hg⟩ := slack
    refine ⟨le_rfl, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩ <;>
      constructor <;> linarith only [positive, h]
  constructor
  · intro e; constructor
    · rintro ⟨x, y, z, u, v, ox, _, _, _, _, a1, a2, a3, a4, a5⟩
      simp only [fits, abs_le] at a1 a2 a3 a4 a5
      linarith only [ox, a1.2, a2.1, a3.2, a4.1, a5.2]
    · exact fun h => ⟨_, _, _, _, _, witness e h⟩
  · intro x y z u v; constructor
    · rintro ⟨ox, _, _, _, _, a1, a2, a3, a4, a5⟩
      simp only [fits, abs_le] at a1 a2 a3 a4 a5
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [ox, a1.2, a2.1, a3.2, a4.1, a5.2]
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; exact witness _ le_rfl

end MathlibExt.GameTheory.FiveOfficeReferralMiss
