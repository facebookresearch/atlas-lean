/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Targeting two independent tasks with unequal success rewards -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SuccessPrizeSpecialization

/-- **Expected net prize from preparing two independent tasks.** Choose success
probabilities $x,y$ independently in the sense that the trials, conditional on this
choice, succeed independently. Both probabilities may range over the closed unit
interval. Each unit of squared effort costs one half. Any success earns $a+1/2$;
a second success adds only one half, where the premium $a$ is nonnegative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares a player's
feasible choices. The two-task success payments and private costs are specified here. -/
def net (a x y : ℝ) := (a + 1 / 2) * (1 - (1 - x) * (1 - y)) + (1 / 2) * x * y - (x ^ 2 + y ^ 2) / 2

/-- **More generous first-success pay can change the split without raising total effort.**
For every nonnegative premium $a$, compare every pair of feasible success probabilities.
Below one, only the balanced pair with each effort $(a+1/2)/(1+a)$ is optimal. At one,
every feasible pair summing to $3/2$ is optimal, and there are no others. Above one,
only the two ways to combine certain success on one task with probability one half on
the other are optimal. In particular total effort is constant above the boundary even
though the first-success payment continues to grow; the success trials remain independent.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The specialization boundary and the entire optimal set are derived here. -/
theorem choices (a : ℝ) (premium : 0 ≤ a) (x y : ℝ)
    (X : x ∈ Set.Icc 0 1) (Y : y ∈ Set.Icc 0 1) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1,∀ v ∈ Set.Icc (0 : ℝ) 1, net a u v≤net a x y) ↔
      (a<1 ∧ x=(a + 1 / 2) / (1 + a) ∧ y=x) ∨ (a=1 ∧ x + y=3 / 2) ∨
        (1<a ∧ ((x=1 ∧ y=1 / 2) ∨ (y=1 ∧ x=1 / 2))) := by
  let t := (a + 1 / 2) / (1 + a)
  have den : 0<1 + a := by linarith
  have id : t * (1 + a)=a + 1 / 2 := div_mul_cancel₀ _ den.ne'
  have box : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) den.le, (div_le_one den).2 (by linarith)⟩
  have bal u v : net a t t - net a u v=
      (1 + a) * (u + v - 2 * t) ^ 2 / 4 + (1 - a) * (u - v) ^ 2 / 4 := by
    dsimp [net]; linear_combination (u + v - 2 * t) * id
  have corner u v : net a 1 (1 / 2) - net a u v=
      (u + v - 3 / 2) ^ 2 / 2 + (a - 1) * (1 - u) * (1 - v) := by dsimp [net]; ring
  have cen u v (low : a<1) : net a u v≤net a t t ∧ (net a u v=net a t t ↔ u=t ∧ v=u) := by
    have n := mul_nonneg den.le (sq_nonneg (u + v - 2 * t))
    have m := mul_nonneg (sub_nonneg.mpr low.le) (sq_nonneg (u - v))
    refine ⟨by linarith only [bal u v, n, m], ?_⟩; constructor
    · intro eq; have s : u + v - 2 * t=0 := by
        by_contra ne; have z := mul_pos den (sq_pos_of_ne_zero ne)
        linarith only [bal u v, eq, m, z]
      have g : u - v=0 := by
        by_contra ne; have z := mul_pos (sub_pos.mpr low) (sq_pos_of_ne_zero ne)
        linarith only [bal u v, eq, n, z]
      exact ⟨by linarith only [s, g], by linarith only [g]⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have endpt u v (hu : u≤1) (hv : v≤1) (hi : 1≤a) : net a u v≤net a 1 (1 / 2) ∧
      (net a u v=net a 1 (1 / 2) ↔ u + v=3 / 2 ∧ (a=1 ∨ u=1 ∨ v=1)) := by
    have n := mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hu)) (sub_nonneg.mpr hv)
    refine ⟨by linarith only [corner u v, n, sq_nonneg (u + v - 3 / 2)], ?_⟩; constructor
    · intro eq; have s : u + v=3 / 2 := by
        by_contra ne; nlinarith only [eq, corner u v, n, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      have c := corner u v; rw [s] at c
      have z : (a - 1) * (1 - u) * (1 - v)=0 := by linarith only [c, eq]
      rcases mul_eq_zero.mp z with a|a
      · rcases mul_eq_zero.mp a with t|t
        · exact ⟨s, Or.inl (sub_eq_zero.mp t)⟩
        · exact ⟨s, Or.inr (Or.inl (sub_eq_zero.mp t).symm)⟩
      · exact ⟨s, Or.inr (Or.inr (sub_eq_zero.mp a).symm)⟩
    · rintro ⟨s, q⟩; have z := corner u v; rw [s] at z
      have e : (a - 1) * (1 - u) * (1 - v)=0 := by rcases q with t|t|t <;> rw [t] <;> ring
      rw [e] at z; linarith only [z]
  constructor
  · intro best; rcases lt_trichotomy a 1 with l|e|h
    · exact Or.inl ⟨l, (cen x y l).2.1 (le_antisymm (cen x y l).1 (best t box t box))⟩
    all_goals have g := best 1 (by constructor <;> norm_num) (1 / 2) (by constructor <;> norm_num)
    · exact Or.inr (Or.inl ⟨e, ((endpt x y X.2 Y.2 e.ge).2.1 (le_antisymm
          (endpt x y X.2 Y.2 e.ge).1 g)).1⟩)
    · obtain ⟨s, eq⟩ := (endpt x y X.2 Y.2 h.le).2.1 (le_antisymm (endpt x y X.2 Y.2 h.le).1 g)
      rcases eq.resolve_left h.ne' with q|q <;> apply Or.inr <;> apply Or.inr
      · exact ⟨h, Or.inl ⟨q, by linarith only [s, q]⟩⟩
      · exact ⟨h, Or.inr ⟨q, by linarith only [s, q]⟩⟩
  · rintro (⟨l, rfl, rfl⟩|⟨e, s⟩|⟨h, q⟩) u hu v hv
    · exact (cen u v l).1
    · exact (endpt u v hu.2 hv.2 e.ge).1.trans (((endpt x y X.2 Y.2 e.ge).2.2
        ⟨s, Or.inl e⟩).symm.le)
    · have z : x + y=3 / 2 ∧ (a=1 ∨ x=1 ∨ y=1) := by
        rcases q with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> norm_num
      exact (endpt u v hu.2 hv.2 h.le).1.trans (((endpt x y X.2 Y.2 h.le).2.2 z).symm.le)

end MathlibExt.GameTheory.SuccessPrizeSpecialization
