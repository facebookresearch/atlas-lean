/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Counting successful trials under a performance contract -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoTargetSuccessPay

/-- **Expected compensation less the cost of effort.** A worker chooses a real success
probability $x$ from the closed unit interval. Three trials are independent and have
that same probability. After zero, one, two or three successes the employer pays the
corresponding real wage $a,b,c,d$. Private effort costs $x^4$. No wage ordering is built
into the schedule; the participation decision is not part of this model.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares a player's
available actions. The count-contingent payments and effort technology are specified here. -/
def net (a b c d x : ℝ) :=
  a * (1 - x) ^ 3 + 3 * b * x * (1 - x) ^ 2 + 3 * c * x ^ 2 * (1 - x) + d * x ^ 3 - x ^ 4

/-- **Supporting two interior target efforts forces a wage cut after the second success.**
Choose any two targets $0<l<h<1$. For every real four-wage contract, both targets are
best among all efforts in $[0,1]$ exactly when the net payoff, up to a constant, equals
the negative product of the two squared distances to the targets. Then no other effort
is best and the payment for two successes is strictly below that for one. This is not
a consequence of allowing negative wages: some schedule with four nonnegative wages
implements the pair. The additive constant in compensation is unrestricted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns optimal
unilateral choices. The two-target implementation and nonmonotonicity are derived here. -/
theorem implement (l h : ℝ) (targets : 0 < l ∧ l < h ∧ h < 1) :
    let best := fun a b c d x : ℝ => x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, net a b c d y≤net a b c d x
    let shape := fun a b c d : ℝ => ∀ x : ℝ,
      net a b c d x=net a b c d l - (x - l) ^ 2 * (x - h) ^ 2
    (∀ a b c d : ℝ, (best a b c d l ∧ best a b c d h ↔ shape a b c d) ∧
      (shape a b c d → c<b ∧ ∀ x, best a b c d x ↔ x=l ∨ x=h)) ∧
      ∃ a b c d : ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ shape a b c d := by
  intro best shape
  have lo : l ∈ Set.Ioo (0 : ℝ) 1 := ⟨targets.1, targets.2.1.trans targets.2.2⟩
  have hi : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨targets.1.trans targets.2.1, targets.2.2⟩
  have lh := sub_ne_zero.mpr targets.2.1.ne
  have crit a b c d x (inside : x ∈ Set.Ioo (0 : ℝ) 1) (win : best a b c d x) :
      3 * (-a + 3 * b - 3 * c + d) * x ^ 2 + 2 * (3 * a - 6 * b + 3 * c) * x
          +3 * (b - a) - 4 * x ^ 3=0 := by
    have localMax : IsLocalMax (net a b c d) x := by
      filter_upwards [Ioo_mem_nhds inside.1 inside.2] with y hy
      exact win.2 y ⟨hy.1.le, hy.2.le⟩
    have deriv : HasDerivAt (net a b c d)
        (3 * (-a + 3 * b - 3 * c + d) * x ^ 2 + 2 * (3 * a - 6 * b + 3 * c) * x
          +3 * (b - a) - 4 * x ^ 3) x := by
      let F := fun t : ℝ => (1 : ℝ) - t
      have id := hasDerivAt_id x
      have neg : HasDerivAt F (0 - 1) x := (hasDerivAt_const x (1 : ℝ)).sub id
      have w := (((((neg.pow 3).const_mul a).add
          ((id.const_mul (3 * b)).mul (neg.pow 2))).add
          (((id.pow 2).const_mul (3 * c)).mul neg)).add ((id.pow 3).const_mul d)).sub (id.pow 4)
      convert w using 1
      · funext y; rfl
      · dsimp [F]; ring
    exact deriv.deriv.symm.trans localMax.deriv_eq_zero
  constructor
  · intro a b c d
    let A := -a + 3 * b - 3 * c + d - 2 * (l + h)
    let B := 3 * a - 6 * b + 3 * c + l ^ 2 + h ^ 2 + 4 * l * h
    let C := 3 * (b - a) - 2 * l * h * (l + h)
    have fromShape (s : shape a b c d) x : best a b c d x ↔ x=l ∨ x=h := by
      constructor
      · rintro ⟨_, win⟩; have v := win l ⟨lo.1.le, lo.2.le⟩; rw [s x] at v
        by_contra! ne
        nlinarith only [v, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne.1))
            (sq_pos_of_ne_zero (sub_ne_zero.mpr ne.2))]
      · rintro (e|e) <;> subst x
        · refine ⟨⟨lo.1.le, lo.2.le⟩, ?_⟩; intro y _; rw [s y]
          exact sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        · refine ⟨⟨hi.1.le, hi.2.le⟩, ?_⟩; intro y _; rw [s y, s h]
          simpa using (mul_nonneg (sq_nonneg (y - l)) (sq_nonneg (y - h)))
    have coeff (wins : best a b c d l ∧ best a b c d h) : A=0 ∧ B=0 ∧ C=0 := by
      have v := le_antisymm (wins.2.2 l ⟨lo.1.le, lo.2.le⟩) (wins.1.2 h ⟨hi.1.le, hi.2.le⟩)
      have d1 : 3 * A * l ^ 2 + 2 * B * l + C=0 := by
        dsimp [A, B, C]; linear_combination crit a b c d l lo wins.1
      have d2 : 3 * A * h ^ 2 + 2 * B * h + C=0 := by
        dsimp [A, B, C]; linear_combination crit a b c d h hi wins.2
      have vd : (l - h) * (A * (l ^ 2 + l * h + h ^ 2) + B * (l + h) + C)=0 := by
        dsimp [A, B, C]; dsimp [net] at v; linear_combination v
      have z := (mul_eq_zero.mp vd).resolve_left lh
      have az : A * (l - h) ^ 2=0 := by linear_combination d1 + d2 - 2 * z
      have aa := (mul_eq_zero.mp az).resolve_right (pow_ne_zero _ lh)
      have bz : (2 * B) * (l - h)=0 := by rw [aa] at d1 d2; linarith only [d1, d2]
      have bb : B=0 := by have t := (mul_eq_zero.mp bz).resolve_right lh; linarith
      exact ⟨aa, bb, by rw [aa, bb] at d1; linarith⟩
    have wins (s : shape a b c d) := And.intro ((fromShape s l).2 (Or.inl rfl))
        ((fromShape s h).2 (Or.inr rfl))
    refine ⟨⟨?_, wins⟩, ?_⟩
    · intro w x; obtain ⟨u, v, z⟩ := coeff w; dsimp [A, B, C] at u v z; dsimp [net]
      linear_combination (x ^ 3 - l ^ 3) * u + (x ^ 2 - l ^ 2) * v + (x - l) * z
    · intro s; obtain ⟨_, v, z⟩ := coeff (wins s); dsimp [B, C] at v z
      refine ⟨?_, fromShape s⟩
      have t := mul_pos (mul_pos lo.1 hi.1) (show 0<2 - l - h by linarith only [lo.2, hi.2])
      nlinarith only [t, v, z, sq_pos_of_pos lo.1, sq_pos_of_pos hi.1]
  · let u := 2 * l * h * (l + h) / 3; let v := 2 * u - (l ^ 2 + 4 * l * h + h ^ 2) / 3
    let z := 2 * (l + h) - 3 * u + 3 * v; let m := |u|+|v|+|z|
    have n := abs_nonneg u; have o := abs_nonneg v; have p := abs_nonneg z
    refine ⟨m, m + u, m + v, m + z, by dsimp [m]; linarith, ?_, ?_, ?_, ?_⟩
    · dsimp [m]; linarith only [neg_abs_le u, o, p]
    · dsimp [m]; linarith only [neg_abs_le v, n, p]
    · dsimp [m]; linarith only [neg_abs_le z, n, o]
    · intro x; dsimp [net, u, v, z]; ring

end MathlibExt.GameTheory.TwoTargetSuccessPay
