/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The generator residual of a stationary finite state projection

An edge carries the occupancy of its origin times its jump rate. Suppose all exits are redirected
to one retained state and the redirected chain is stationary. Each exiting edge adds its current
as positive residual mass at the original destination and subtracts the same mass at the reset
state. The residual acts on `f` by summing `current * (f (destination) - f (reset))` over exits.
For `V ≥ 0`, the test equal to `-V` inside and `V` outside attains the weighted seminorm of this
generator residual. This is not a bound on the difference of stationary distributions.
-/

@[expose] public section

namespace ProbabilityTheory.FiniteProjection

open Finset

variable {α ι : Type*}

/-- The weak action of finitely many edge currents `w e` with origins `a e` and destinations `b e`
on a real test function `f` is the sum of `w e * (f (b e) - f (a e))`. For a jump generator,
`w e` is the mass at the origin times the jump rate. No sign or normalization is required here.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (2.4), (3.31); finite-edge form. -/
noncomputable def currentAction (E : Finset ι) (a b : ι → α) (w : ι → ℝ) (f : α → ℝ) : ℝ :=
  ∑ e ∈ E, w e * (f (b e) - f (a e))

variable [DecidableEq α] {S : Finset α} {E : Finset ι} {a : ι → S} {b : ι → α}
  {w : ι → ℝ} {l : S}

/-- Suppose the edges `E` originate in a finite set `S`. If redirecting every edge leaving `S`
to `l ∈ S` makes the weak action of the currents `w` zero on test function `f`, the original
action on `f` is the sum over exiting edges of `w e * (f (b e) - f l)`, using their original
destinations `b e`. The equality needs neither nonnegativity nor distinct destinations.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (3.14), (3.31)–(3.32); derived here. -/
theorem residual_eq_exit_sum (f : α → ℝ)
    (h : currentAction E (fun e ↦ (a e : α)) (fun e ↦ if b e ∈ S then b e else ↑l) w f = 0) :
    currentAction E (fun e ↦ (a e : α)) b w f =
      ∑ e ∈ E, if b e ∈ S then 0 else w e * (f (b e) - f l) := by
  calc
    _ = currentAction E (fun e ↦ (a e : α)) b w f -
        currentAction E (fun e ↦ (a e : α)) (fun e ↦ if b e ∈ S then b e else ↑l) w f := by
      rw [h, sub_zero]
    _ = _ := by
      unfold currentAction
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro e _
      by_cases he : b e ∈ S
      · simp [he]
      · simp [he]
        ring

/-- For nonnegative edge currents on `E` from the finite set `S`, stationary on all real tests
after redirection to `l ∈ S`, let `V ≥ 0`. On all tests with `|f| ≤ V`, the original action
has absolute value at most the sum of `w e * (V (b e) + V l)` over exits. A test attains
that sum even for zero outflow. It is the weighted seminorm of the residual for `V ≥ 0`,
and a weighted norm when `V` is strictly positive at every state.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (3.31)–(3.32); sharp bound derived here. -/
theorem sharp_destination_residual (hw : ∀ e ∈ E, 0 ≤ w e) (V : α → ℝ) (hV : ∀ x, 0 ≤ V x)
    (h : ∀ f : α → ℝ,
      currentAction E (fun e ↦ (a e : α)) (fun e ↦ if b e ∈ S then b e else ↑l) w f = 0) :
    let B := ∑ e ∈ E, if b e ∈ S then 0 else w e * (V (b e) + V l)
    (∀ f : α → ℝ, (∀ x, |f x| ≤ V x) → |currentAction E (fun e ↦ (a e : α)) b w f| ≤ B) ∧
      ∃ f : α → ℝ, (∀ x, |f x| ≤ V x) ∧ currentAction E (fun e ↦ (a e : α)) b w f = B := by
  dsimp only
  constructor
  · intro f hf
    rw [residual_eq_exit_sum (a := a) (l := l) f (h f)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he ↦ ?_)
    by_cases hb : b e ∈ S
    · simp [hb]
    · simp only [hb, ite_false, abs_mul, abs_of_nonneg (hw e he)]
      apply mul_le_mul_of_nonneg_left _ (hw e he)
      calc |f (b e) - f l| ≤ |f (b e)| + |-(f l)| := by
            simpa only [sub_eq_add_neg] using abs_add_le (f (b e)) (-(f l))
        _ ≤ V (b e) + V l := by rw [abs_neg]; exact add_le_add (hf _) (hf _)
  · let f (x : α) := if x ∈ S then -V x else V x
    refine ⟨f, fun x ↦ ?_, ?_⟩
    · by_cases hx : x ∈ S <;> simp [f, hx, abs_of_nonneg (hV x)]
    · rw [residual_eq_exit_sum (a := a) (l := l) f (h f)]
      apply sum_congr rfl
      intro e _
      by_cases hb : b e ∈ S <;> simp [hb, f, l.property]

end ProbabilityTheory.FiniteProjection
