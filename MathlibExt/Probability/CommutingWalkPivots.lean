/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Order-independent elimination of walk states

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. Vadhan describes a graph walk and
its row evolution. Reward equations, pivot conditions and the commutation identity are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommutingWalkPivots
open Finset
variable {I : Type*}

/-- **Single-state bypass.** For an indexed transition table and a state to remove, add to
an entry the path weight through that state, summed over any number of self-loops. Only the
entries whose endpoints survive are interpreted as the new kernel. The stochastic meaning
requires a self-loop probability strictly below one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The source gives one-step
transition matrices. This rational elimination operation is defined here. -/
noncomputable def pivot (P : I → I → ℝ) (a i j : I) := P i j + P i a*P a j/(1-P a a)

/-- **Reduced immediate reward.** For a reward equation on states, account for the expected
reward at the eliminated state before exiting. This is a reward correction, not a transition
probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The random-walk matrix is the
source setting. The affine reward correction is derived here. -/
noncomputable def reward (P : I → I → ℝ) (b : I → ℝ) (a i : I) := b i + P i a*b a/(1-P a a)

/-- **Exact elimination of an affine reward equation.** On a finite state set, with real
coefficients and a pivot diagonal different from one, the original equations are equivalent
to the reduced equations away from the pivot together with a unique formula for its value.
No nonnegativity or invertibility of the entire matrix is required for this algebraic step.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The source describes row-matrix
evolution. Elimination and recovery of the reward unknown are proved here. -/
theorem eliminate [Fintype I] [DecidableEq I] (P : I → I → ℝ) (b u : I → ℝ) (a : I)
    (ha : P a a ≠ 1) :
    let S := univ.erase a
    (∀ i, u i = b i + ∑ j, P i j*u j) ↔
      u a = (b a + ∑ j ∈ S, P a j*u j)/(1-P a a) ∧
      ∀ i ∈ S, u i = reward P b a i + ∑ j ∈ S, pivot P a i j*u j := by
  intro S
  have nz : 1-P a a ≠ 0 := sub_ne_zero.mpr ha.symm
  have sp i : (∑ j, P i j*u j) = (∑ j ∈ S, P i j*u j) + P i a*u a :=
    (sum_erase_add univ _ (mem_univ a)).symm
  have pvt : u a = b a + ∑ j, P a j*u j ↔ u a = (b a + ∑ j ∈ S, P a j*u j)/(1-P a a) := by
    rw [sp,eq_div_iff nz]; constructor <;> intro h <;> linarith
  have localEq (i : I) (h : u a*(1-P a a) = b a + ∑ j ∈ S, P a j*u j) :
      b i + ∑ j, P i j*u j = reward P b a i + ∑ j ∈ S, pivot P a i j*u j := by
    have e j : pivot P a i j*u j = P i j*u j + (P i a/(1-P a a))*(P a j*u j) := by
      unfold pivot; ring
    simp_rw [e]; rw [sum_add_distrib,← mul_sum,sp]; unfold reward
    rw [show (∑ j ∈ S, P a j*u j) = u a*(1-P a a)-b a by linarith]; field_simp; ring
  constructor
  · intro H; have h := pvt.mp (H a)
    exact ⟨h,fun i _ ↦ (H i).trans (localEq i ((eq_div_iff nz).mp h))⟩
  · rintro ⟨h,H⟩ i; by_cases e : i=a
    · subst i; exact pvt.mpr h
    · exact (H i (mem_erase.mpr ⟨e,mem_univ _⟩)).trans (localEq i ((eq_div_iff nz).mp h)).symm

/-- **Stochasticity survives an escaping pivot.** On finitely many states with nonnegative
unit-sum transition rows, removing a state with self-loop probability below one leaves finite
nonnegative rows summing to one over the other states.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The source defines transition
probabilities. The row invariant after a rational pivot is derived here. -/
theorem stochastic [Fintype I] [DecidableEq I] (P : I → I → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1) (a : I) (ha : P a a < 1) (i : I) :
    (∀ j, 0 ≤ pivot P a i j) ∧ (∑ j ∈ univ.erase a, pivot P a i j) = 1 := by
  refine ⟨fun j ↦ add_nonneg (hp ..) (div_nonneg (mul_nonneg (hp ..) (hp ..)) (by linarith)),?_⟩
  have sp k : (∑ j ∈ univ.erase a, P k j) = 1-P k a := by
    have e := sum_erase_add univ (P k) (mem_univ a); rw [hs] at e; linarith
  unfold pivot; rw [sum_add_distrib,← sum_div,← mul_sum,sp,sp]; field_simp; ring

/-- **Two escaping pivots commute.** For a real transition table suppose both self-loops are
below one and the determinant of the two-state escape block is positive. Each second pivot is
then legal, and the two orders give identical entries on the surviving states. No symmetry or
reversibility is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The book considers graph walks but
does not give this pivot theorem. Positivity and commutation are derived here. -/
theorem commute (P : I → I → ℝ) (a b : I) (ha : P a a < 1) (hb : P b b < 1)
    (hd : 0 < (1 - P a a) * (1 - P b b) - P a b * P b a) (i j : I) :
    pivot P a b b < 1 ∧ pivot P b a a < 1 ∧ pivot (pivot P a) b i j = pivot (pivot P b) a i j := by
  let D := (1 - P a a) * (1 - P b b) - P a b * P b a
  have left : 1-pivot P a b b = D/(1-P a a) := by unfold pivot D; field_simp; ring
  have right : 1-pivot P b a a = D/(1-P b b) := by unfold pivot D; field_simp; ring
  have pos : 0 < D := hd
  refine ⟨sub_pos.mp (left ▸ div_pos pos (sub_pos.mpr ha)),
    sub_pos.mp (right ▸ div_pos pos (sub_pos.mpr hb)),?_⟩
  unfold pivot; change _ + _ / (1-pivot P a b b) = _ + _ / (1-pivot P b a a)
  rw [left,right]; field_simp; dsimp [D]; ring

end MathlibExt.Probability.CommutingWalkPivots
