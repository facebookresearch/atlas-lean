/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Pledging a pair of independently productive assets -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.JointProjectRecourse

/-- **Owner's payoff after promising a single joint repayment.** Two unit assets
succeed independently with the owner's chosen probabilities $x,y$. Promise $d≤1$
if at least one succeeds and nothing otherwise. Effort costs $k(x²+y²)/2$.
The owner keeps all realized production left after the actual debt repayment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
strategies. The project outputs, costs and recourse rule are specified here. -/
def retained (k d x y : ℝ) :=
  x + y - d * (x * (1 - y) + (1 - x) * y + x * y) - k * (x ^ 2 + y ^ 2) / 2

/-- **Half a unit of joint face exceeds the funding capacity of two separate loans.**
Let $k>1$. Two separately secured loans may choose any faces $a,b$ in the unit
interval; each pays only on its own project's success. Find the unique effort pair
under either financing method. At the same positive face $d<1$ for each separate
loan or for one shared loan, the latter provides at least as much expected funding
exactly when $k(3d-1)≥2d²$. At joint face one half it beats even the highest separate
funding over all asymmetric faces. Both efforts are then strictly higher than under
the unique separate plan maximizing funding. All comparisons use repayments at the
owner's chosen efforts, not the face values or repayments at fixed effort.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the alternative
choice comparison. The financing and effort comparisons are derived here. -/
theorem recourse (k : ℝ) (costly : 1 < k) :
    let I := Set.Icc (0 : ℝ) 1; let joint := fun d : ℝ => (1 - d) / (k - d)
    let solo := fun a : ℝ => (1 - a) / k
    let localNet := fun a b x y : ℝ => (1 - a) * x + (1 - b) * y - k * (x ^ 2 + y ^ 2) / 2
    let A := fun a b : ℝ => a * solo a + b * solo b
    let B := fun d : ℝ => d * (1 - (1 - joint d) ^ 2)
    (∀ a ∈ I,∀ b ∈ I, solo a ∈ I ∧ solo b ∈ I ∧ ∀ x y : ℝ,
      localNet a b x y≤localNet a b (solo a) (solo b) ∧
        (localNet a b x y=localNet a b (solo a) (solo b) ↔ x=solo a ∧ y=solo b)) ∧
      (∀ d ∈ I, joint d ∈ I ∧ ∀ x y : ℝ, retained k d x y≤retained k d (joint d) (joint d) ∧
        (retained k d x y=retained k d (joint d) (joint d) ↔ x=joint d ∧ y=joint d)) ∧
      (∀ d ∈ Set.Ioo (0 : ℝ) 1, (A d d≤B d ↔ 2 * d ^ 2≤k * (3 * d - 1))) ∧
      (∀ a b : ℝ, A a b≤1 / (2 * k) ∧ (A a b=1 / (2 * k) ↔ a=1 / 2 ∧ b=1 / 2)) ∧
      1 / (2 * k)<B (1 / 2) ∧ solo (1 / 2)<joint (1 / 2) := by
  intro I joint solo localNet A B; have kp : 0<k := by linarith
  have eq a : solo a * k=1 - a := div_mul_cancel₀ _ kp.ne'
  have eqj d (lt : d<k) : joint d * (k - d)=1 - d := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
  have inside a (ha : a ∈ I) : solo a ∈ I := by
    exact ⟨div_nonneg (sub_nonneg.mpr ha.2) kp.le, (div_le_one kp).2 (by linarith [ha.1])⟩
  have squares (x y : ℝ) : 0≤x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg y)
  have both {x y : ℝ} (zero : x ^ 2 + y ^ 2≤0) : x=0 ∧ y=0 := by
    constructor <;> by_contra h <;>
      nlinarith only [zero, sq_nonneg x, sq_nonneg y, sq_pos_of_ne_zero h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb; refine ⟨inside a ha, inside b hb, ?_⟩; intro x y
    have gap : 2 * (localNet a b (solo a) (solo b) - localNet a b x y)=
        k * ((x - solo a) ^ 2 + (y - solo b) ^ 2) := by
      dsimp [localNet]; linear_combination 2 * (x - solo a) * (eq a) + 2 * (y - solo b) * (eq b)
    have nn := mul_nonneg kp.le (squares (x - solo a) (y - solo b))
    refine ⟨by linarith only [gap, nn], ?_, ?_⟩
    · intro hit; rw [hit, sub_self, mul_zero] at gap
      have pair := both (le_of_eq ((mul_eq_zero.mp gap.symm).resolve_left kp.ne'))
      exact ⟨sub_eq_zero.mp pair.1, sub_eq_zero.mp pair.2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · intro d hd; have m : 0<k - d := by linarith [hd.2]
    refine ⟨⟨div_nonneg (sub_nonneg.mpr hd.2) m.le, (div_le_one m).2 (by linarith)⟩, ?_⟩
    intro x y; let z := joint d; have eff : z * (k - d)=1 - d := eqj d (by linarith)
    have gap : 2 * (retained k d z z - retained k d x y)=
        (k - d) * ((x - z) ^ 2 + (y - z) ^ 2) + d * (x - y) ^ 2 := by
      dsimp [retained]; linear_combination 2 * (x + y - 2 * z) * eff
    have lhs := mul_nonneg m.le (squares (x - z) (y - z))
    have rhs := mul_nonneg hd.1 (sq_nonneg (x - y))
    refine ⟨by linarith only [gap, lhs, rhs], ?_, ?_⟩
    · intro hit; change retained k d x y=retained k d z z at hit
      rw [hit, sub_self, mul_zero] at gap
      have zero : (k - d) * ((x - z) ^ 2 + (y - z) ^ 2)=0 := by linarith only [gap, lhs, rhs]
      obtain ⟨u, v⟩ := both (le_of_eq ((mul_eq_zero.mp zero).resolve_left m.ne'))
      exact ⟨sub_eq_zero.mp u, sub_eq_zero.mp v⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · intro d hd; have m : 0<k - d := by linarith [hd.2]
    have gap : (B d - A d d) * (k * (k - d) ^ 2)=d * (1 - d) * (k * (3 * d - 1) - 2 * d ^ 2) := by
      dsimp [B, A, joint, solo]; field_simp; ring
    have left : 0<k * (k - d) ^ 2 := by positivity
    have right : 0<d * (1 - d) := mul_pos hd.1 (sub_pos.mpr hd.2)
    rw [← sub_nonneg,← mul_nonneg_iff_of_pos_right left, gap,
      mul_nonneg_iff_of_pos_left right, sub_nonneg]
  · intro a b; have form : (1 / (2 * k) - A a b) * k=(a - 1 / 2) ^ 2 + (b - 1 / 2) ^ 2 := by
      dsimp [A, solo]; field_simp; ring
    have non := squares (a - 1 / 2) (b - 1 / 2)
    refine ⟨?_, ?_, ?_⟩
    · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right kp).mp (by rw [form]; exact non))
    · intro hit; rw [hit, sub_self, zero_mul] at form; obtain ⟨u, v⟩ := both form.ge
      exact ⟨sub_eq_zero.mp u, sub_eq_zero.mp v⟩
    · rintro ⟨rfl, rfl⟩; dsimp [A, solo]; field_simp; ring
  · have m : 0<2 * k - 1 := by linarith
    have z : joint (1 / 2)=1 / (2 * k - 1) := by dsimp [joint]; field_simp; ring
    have gap : (B (1 / 2) - 1 / (2 * k)) * (2 * k * (2 * k - 1) ^ 2)=k - 1 := by
      dsimp only [B]; rw [z]; field_simp; ring
    by_contra! bad
    nlinarith only [gap, costly, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad)
      (show 0≤2 * k * (2 * k - 1) ^ 2 by positivity)]
  · dsimp [solo, joint]; apply (div_lt_div_iff₀ kp (by linarith)).2; linarith

end MathlibExt.GameTheory.JointProjectRecourse
