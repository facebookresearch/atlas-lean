/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Stationary responder shares under two-state proposer recognition -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MarkovProposerShares

/-- **Stationary responder indifference for division of a unit surplus.** Write $x$ for
player A's share when A proposes and $y$ for A's share when B proposes. After a rejection,
A proposes next with probability $p$ if A proposed now, or $q$ if B proposed now. The
one-period discounts are $a$ for A and $b$ for B. With immediate division, the responder
gets exactly the discounted expected continuation share; the proposer keeps the rest.
Only this system of stationary offer equations is imposed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 12.2, p. 215, asks about alternating
offers and delay. The Markov recognition equations are defined here. -/
def Offers (a b p q x y : ℝ) :=
  1 - x = b * (p * (1 - x) + (1 - p) * (1 - y)) ∧ y = a * (q * x + (1 - q) * y)

/-- **Unique stationary shares and recognition premium.** Suppose both discounts lie in
$[0,1)$ and both recognition probabilities in $[0,1]$. Set $A=aq/(1-a)$ and
$B=b(1-p)/(1-b)$. Then A's two shares are uniquely $(1+A)/(1+A+B)$ when proposing and
$A/(1+A+B)$ when responding. Both are feasible and the first is strictly larger. Their
difference is $1/(1+A+B)$, including at deterministic recognition boundaries and at zero
discounts. This uniqueness concerns the stationary indifference equations, not all possible
equilibrium strategies.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 12.2, p. 215, uses alternating offers.
The two-state formulas with unequal discounts are proved here. -/
theorem shares (a b p q : ℝ) (ha : a ∈ Set.Ico (0 : ℝ) 1) (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let A := a * q / (1 - a); let B := b * (1 - p) / (1 - b); let D := 1 + A + B
    (∀ x y, Offers a b p q x y ↔ x=(1 + A) / D ∧ y=A / D) ∧
      0 ≤ A / D ∧ (1 + A) / D ≤ 1 ∧ (1 + A) / D - A / D = 1 / D ∧ 0 < 1 / D := by
  intro A B D
  have za := sub_pos.mpr ha.2; have zb := sub_pos.mpr hb.2
  have ai : A * (1 - a) = a * q := div_mul_cancel₀ _ za.ne'
  have bi : B * (1 - b) = b * (1 - p) := div_mul_cancel₀ _ zb.ne'
  have na : 0 ≤ A := div_nonneg (mul_nonneg ha.1 hq.1) za.le
  have nb : 0 ≤ B := div_nonneg (mul_nonneg hb.1 (sub_nonneg.mpr hp.2)) zb.le
  have dpos : 0 < D := by dsimp [D]; linarith
  have spec (x y : ℝ) : Offers a b p q x y ↔ (1 - x)=B * (x - y) ∧ y=A * (x - y) := by
    dsimp [Offers]; constructor <;> rintro ⟨u, v⟩
    · constructor
      · apply mul_right_cancel₀ zb.ne'; rw [mul_right_comm, bi]; linarith
      · apply mul_right_cancel₀ za.ne'; rw [mul_right_comm, ai]; linarith
    · constructor <;> nlinarith [congrArg (· * (1 - b)) u, congrArg (· * (1 - a)) v,
        congrArg (· * (x - y)) ai, congrArg (· * (x - y)) bi]
  constructor
  · intro x y; rw [spec]; constructor
    · rintro ⟨u, v⟩; constructor <;> apply (eq_div_iff dpos.ne').2 <;> dsimp [D] <;>
        nlinarith [congrArg (· * A) u, congrArg (· * B) v]
    · rintro ⟨rfl, rfl⟩; constructor
      · field_simp; dsimp [D]; ring
      · ring
  · refine ⟨div_nonneg na dpos.le, (div_le_one dpos).2 (by dsimp [D]; linarith),
      ?_, one_div_pos.mpr dpos⟩
    ring

/-- **When does the proposer have at least a specified premium?** For positive target
premium $z$, the stationary gap is at least $z$ precisely when
$z[(1-a)(1-b)+aq(1-b)+b(1-p)(1-a)]≤(1-a)(1-b)$. Thus at fixed discounts its level sets
are half-planes in the two recognition parameters, intersected with the probability square.
No division by a recognition probability is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 12.2, p. 215, concerns the deterministic
alternation case. The recognition-level criterion is proved here. -/
theorem premium (a b p q x y z : ℝ) (ha : a ∈ Set.Ico (0 : ℝ) 1) (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (ok : Offers a b p q x y) :
    z ≤ x - y ↔
      z * ((1 - a) * (1 - b) + a * q * (1 - b) + b * (1 - p) * (1 - a)) ≤ (1 - a) * (1 - b) := by
  have all := shares a b p q ha hb hp hq; obtain ⟨rfl, rfl⟩ := (all.1 x y).1 ok
  rw [all.2.2.2.1, le_div_iff₀ (one_div_pos.mp all.2.2.2.2)]
  have A := sub_pos.mpr ha.2; have B := sub_pos.mpr hb.2
  rw [← mul_le_mul_iff_left₀ (mul_pos A B)]; field_simp

end MathlibExt.GameTheory.MarkovProposerShares
