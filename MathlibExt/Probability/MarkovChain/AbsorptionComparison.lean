/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Superharmonic functions and absorption probabilities of a finite Markov chain

Let `P` be a stochastic matrix on a finite state space `X` and `B` a finite set of absorbing
states, `P(b, b) = 1` for `b ∈ B`. For `b ∈ B` let
`h_b(x) = limUnder atTop fun n => Pⁿ(x, b)` be the probability that the chain started at `x` is
absorbed at `b` (`Matrix.tendsto_pow_apply_of_absorbing`). A function `u : X → ℝ` is
*superharmonic outside `B`* when `∑_y P(x, y) u(y) ≤ u(x)` for every `x ∉ B`, and
*subharmonic outside `B`* under the reverse inequality. This file compares such functions with
the harmonic extension `x ↦ ∑_{b ∈ B} h_b(x) u(b)` of their values on `B`, without optional
stopping: the iterates `Pⁿ u` of a superharmonic function decrease, and they converge on `B`.

## Main results

* `Matrix.sum_limUnder_pow_apply_mul_le_of_nonneg`: a nonnegative function that is superharmonic
  outside `B` satisfies `∑_{b ∈ B} h_b(x) u(b) ≤ u(x)`.
* `Matrix.sum_limUnder_pow_apply_eq_one`: if every state outside `B` reaches `B` with positive
  probability, the chain is absorbed in `B` with probability one, `∑_{b ∈ B} h_b(x) = 1`.
* `Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic`,
  `Matrix.le_sum_limUnder_pow_apply_mul_of_subharmonic`: under that reachability hypothesis, a
  function that is superharmonic (resp. subharmonic) outside `B` lies above (resp. below) the
  harmonic extension `∑_{b ∈ B} h_b(x) u(b)` of its values on `B`.
* `Matrix.sum_pow_apply_mul_le_of_superharmonic`: for a stochastic matrix, the iterates
  `∑_y Pⁿ(x, y) u(y)` of a function that is superharmonic at every state lie below it.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §1.3 (hitting probabilities
  and their first-step equations).
* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society (2017), Section 9.2.
-/

@[expose] public section

open Finset Filter Topology

namespace Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}

/-- **The iterates of a superharmonic function lie below it.** Let `P` be a stochastic matrix on a
finite state space and `u` a function with `∑_y P(x, y) u(y) ≤ u(x)` at every state `x`. Then
`∑_y Pⁿ(x, y) u(y) ≤ u(x)` for every `n` and every state `x`.

Source: derived here, by induction on `n`, from the nonnegativity of the entries of `Pⁿ`. -/
theorem sum_pow_apply_mul_le_of_superharmonic (hP : P ∈ rowStochastic ℝ X) {u : X → ℝ}
    (hu : ∀ x, ∑ y, P x y * u y ≤ u x) (n : ℕ) (x : X) :
    ∑ y, (P ^ n) x y * u y ≤ u x := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    have hstep : ∑ y, (P ^ (n + 1)) x y * u y = ∑ k, (P ^ n) x k * ∑ y, P k y * u y := by
      simp only [pow_succ, Matrix.mul_apply, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun y _ => by ring
    calc ∑ y, (P ^ (n + 1)) x y * u y = ∑ k, (P ^ n) x k * ∑ y, P k y * u y := hstep
      _ ≤ ∑ k, (P ^ n) x k * u k := sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hu k) (nonneg_of_mem_rowStochastic (pow_mem hP n))
      _ ≤ u x := ih x

-- For a stochastic matrix, the first-step mean of any function at an absorbing state is its value.
private theorem sum_apply_mul_of_absorbing (hP : P ∈ rowStochastic ℝ X) {b : X} (hb : P b b = 1)
    (u : X → ℝ) : ∑ y, P b y * u y = u b := by
  rw [Fintype.sum_eq_single b fun y hy => by rw [apply_of_absorbing hP hb y]; simp [hy], hb,
    one_mul]

/-- **A nonnegative superharmonic function dominates the absorption probabilities.** Let `P` be a
stochastic matrix on a finite state space `X` and `B` a finite set of absorbing states,
`P(b, b) = 1` for `b ∈ B`, and let `h_b(x) = limUnder atTop fun n => Pⁿ(x, b)`. If `u : X → ℝ` is
nonnegative and `∑_y P(x, y) u(y) ≤ u(x)` for every `x ∉ B`, then
`∑_{b ∈ B} h_b(x) u(b) ≤ u(x)` for every state `x`.

Source: derived here from the decrease of the iterates `Pⁿ u` and the convergence of `Pⁿ(x, b)`
(`Matrix.tendsto_pow_apply_of_absorbing`), as for the minimality of hitting probabilities among
nonnegative solutions of the first-step equations (J. R. Norris, *Markov Chains* (1997), §1.3). -/
theorem sum_limUnder_pow_apply_mul_le_of_nonneg (hP : P ∈ rowStochastic ℝ X) {B : Finset X}
    (habs : ∀ b ∈ B, P b b = 1) {u : X → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hu : ∀ x ∉ B, ∑ y, P x y * u y ≤ u x) (x : X) :
    ∑ b ∈ B, (limUnder atTop fun n => (P ^ n) x b) * u b ≤ u x := by
  have hu' : ∀ x, ∑ y, P x y * u y ≤ u x := by
    intro x
    by_cases hx : x ∈ B
    · exact (sum_apply_mul_of_absorbing hP (habs x hx) u).le
    · exact hu x hx
  have hlim : Tendsto (fun n => ∑ b ∈ B, (P ^ n) x b * u b) atTop
      (𝓝 (∑ b ∈ B, (limUnder atTop fun n => (P ^ n) x b) * u b)) :=
    tendsto_finsetSum B fun b hb => (tendsto_pow_apply_of_absorbing hP (habs b hb) x).mul_const _
  refine le_of_tendsto' hlim fun n => ?_
  calc ∑ b ∈ B, (P ^ n) x b * u b ≤ ∑ y, (P ^ n) x y * u y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ B) fun y _ _ =>
          mul_nonneg (nonneg_of_mem_rowStochastic (pow_mem hP n)) (hu0 y)
    _ ≤ u x := sum_pow_apply_mul_le_of_superharmonic hP hu' n x

/-- **Absorption is certain when every state reaches the absorbing set.** Let `P` be a stochastic
matrix on a finite state space `X` and `B` a finite set of absorbing states, `P(b, b) = 1` for
`b ∈ B`, such that every state `x ∉ B` reaches `B`: `Pⁿ(x, b) > 0` for some `n ∈ ℕ` and some
`b ∈ B`. Then `∑_{b ∈ B} limUnder atTop (fun n => Pⁿ(x, b)) = 1` for every state `x`.

Source: D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017),
Section 9.2; derived here from the uniqueness of solutions of the first-step equations
(`Matrix.eq_of_harmonic`), which the sum and the constant `1` both solve. -/
theorem sum_limUnder_pow_apply_eq_one (hP : P ∈ rowStochastic ℝ X) {B : Finset X}
    (habs : ∀ b ∈ B, P b b = 1) (hB : ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P ^ n) x b) (x : X) :
    ∑ b ∈ B, (limUnder atTop fun n => (P ^ n) x b) = 1 := by
  refine eq_of_harmonic hP (B := (B : Set X)) (fun y hy => by simpa using hB y (by simpa using hy))
    (f := fun y => ∑ b ∈ B, limUnder atTop fun n => (P ^ n) y b) (g := fun _ => 1)
    (fun y _ => ?_) (fun y _ => ?_) (fun b' hb' => ?_) x
  · calc ∑ b ∈ B, (limUnder atTop fun n => (P ^ n) y b)
        = ∑ b ∈ B, ∑ z, P y z * limUnder atTop fun n => (P ^ n) z b :=
          sum_congr rfl fun b hb => limUnder_pow_apply_eq_sum_of_absorbing hP (habs b hb) y
      _ = ∑ z, P y z * ∑ b ∈ B, limUnder atTop fun n => (P ^ n) z b := by
          rw [sum_comm]
          exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
  · simp [sum_row_of_mem_rowStochastic hP y]
  · have hb' : b' ∈ B := by simpa using hb'
    rw [sum_eq_single_of_mem b' hb' fun b _ hb => limUnder_pow_apply_eq_zero_of_absorbing hP
      (habs b' hb') (Ne.symm hb), limUnder_pow_apply_self_of_absorbing hP (habs b' hb')]

/-- **A superharmonic function lies above its harmonic extension.** Let `P` be a stochastic
matrix on a finite state space `X` and `B` a finite set of absorbing states, `P(b, b) = 1` for
`b ∈ B`, such that every state `x ∉ B` reaches `B`: `Pⁿ(x, b) > 0` for some `n ∈ ℕ` and some
`b ∈ B`. Let `h_b(x) = limUnder atTop fun n => Pⁿ(x, b)`. If `u : X → ℝ` satisfies
`∑_y P(x, y) u(y) ≤ u(x)` for every `x ∉ B`, then `∑_{b ∈ B} h_b(x) u(b) ≤ u(x)` for every state
`x`.

Source: derived here from the nonnegative case (`Matrix.sum_limUnder_pow_apply_mul_le_of_nonneg`)
applied to `u - min u`, and the certainty of absorption (`Matrix.sum_limUnder_pow_apply_eq_one`).
-/
theorem sum_limUnder_pow_apply_mul_le_of_superharmonic (hP : P ∈ rowStochastic ℝ X)
    {B : Finset X} (habs : ∀ b ∈ B, P b b = 1) (hB : ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P ^ n) x b)
    {u : X → ℝ} (hu : ∀ x ∉ B, ∑ y, P x y * u y ≤ u x) (x : X) :
    ∑ b ∈ B, (limUnder atTop fun n => (P ^ n) x b) * u b ≤ u x := by
  obtain ⟨m, -, hm⟩ := exists_min_image univ u ⟨x, mem_univ x⟩
  have key := sum_limUnder_pow_apply_mul_le_of_nonneg hP habs (u := fun y => u y - u m)
    (fun y => sub_nonneg.mpr (hm y (mem_univ y))) (fun y hy => by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_row_of_mem_rowStochastic hP y, one_mul]
      linarith [hu y hy]) x
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_limUnder_pow_apply_eq_one hP habs hB x,
    one_mul] at key
  linarith

/-- **A subharmonic function lies below its harmonic extension.** Let `P` be a stochastic matrix
on a finite state space `X` and `B` a finite set of absorbing states, `P(b, b) = 1` for `b ∈ B`,
such that every state `x ∉ B` reaches `B`: `Pⁿ(x, b) > 0` for some `n ∈ ℕ` and some `b ∈ B`. Let
`h_b(x) = limUnder atTop fun n => Pⁿ(x, b)`. If `u : X → ℝ` satisfies
`u(x) ≤ ∑_y P(x, y) u(y)` for every `x ∉ B`, then `u(x) ≤ ∑_{b ∈ B} h_b(x) u(b)` for every state
`x`.

Source: derived here from the superharmonic case
(`Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic`) applied to `-u`. -/
theorem le_sum_limUnder_pow_apply_mul_of_subharmonic (hP : P ∈ rowStochastic ℝ X)
    {B : Finset X} (habs : ∀ b ∈ B, P b b = 1) (hB : ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P ^ n) x b)
    {u : X → ℝ} (hu : ∀ x ∉ B, u x ≤ ∑ y, P x y * u y) (x : X) :
    u x ≤ ∑ b ∈ B, (limUnder atTop fun n => (P ^ n) x b) * u b := by
  have key := sum_limUnder_pow_apply_mul_le_of_superharmonic hP habs hB (u := fun y => -u y)
    (fun y hy => by simp only [mul_neg, sum_neg_distrib]; linarith [hu y hy]) x
  simp only [mul_neg, sum_neg_distrib] at key
  linarith

end Matrix
