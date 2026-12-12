/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Real orbits of the quadratic map $t\mapsto t^2+t$

The interval $[-1,0]$ is invariant. Outside that interval the iterates eventually have
positive increments bounded away from zero.
-/

public section

open Filter Set Topology

namespace Real

variable {x : ℕ → ℝ}

private lemma monotone_quadratic_recursion (h : ∀ n, x (n + 1) = x n ^ 2 + x n) : Monotone x :=
  monotone_nat_of_le_succ fun n ↦ by rw [h]; linarith [sq_nonneg (x n)]

/-- **Linear lower bound for a quadratic orbit with nonnegative seed.** Let $(x_n)_{n\ge0}$
be real with $x_0\ge0$ and $x_{n+1}=x_n^2+x_n$ for every $n\ge0$. Then
$x_n\ge x_0+n x_0^2$ for every $n\ge0$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.2, Example 2.2.9, p. 67,
https://www.jirka.org/ra/. The example gives unboundedness for seed $1$. The explicit
bound for arbitrary nonnegative seeds is derived here. -/
theorem quadratic_recursion_linear_lower_bound (h : ∀ n, x (n + 1) = x n ^ 2 + x n)
    (h₀ : 0 ≤ x 0) (n : ℕ) : x 0 + (n : ℝ) * x 0 ^ 2 ≤ x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : x 0 ≤ x n := monotone_quadratic_recursion h (Nat.zero_le n)
    have hs : x 0 ^ 2 ≤ x n ^ 2 := by gcongr
    rw [h n, Nat.cast_succ]
    nlinarith

private lemma quadratic_recursion_escape_pos (h : ∀ n, x (n + 1) = x n ^ 2 + x n)
    (h₀ : 0 < x 0) : Tendsto x atTop atTop := by
  apply tendsto_atTop_mono (quadratic_recursion_linear_lower_bound h h₀.le)
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos h₀))

/-- **Escape outside the convergence interval for a quadratic recurrence.** Suppose the
real sequence $(x_n)_{n\ge0}$ satisfies $x_{n+1}=x_n^2+x_n$ for each $n\ge0$. If $x_0$
lies outside the closed interval $[-1,0]$, then $x_n\to+\infty$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.2, Exercise 2.2.14, p. 72,
https://www.jirka.org/ra/. The exercise asserts nonconvergence outside $[-1,0]$;
escape to positive infinity is derived here. -/
theorem quadratic_recursion_tendsto_atTop (h : ∀ n, x (n + 1) = x n ^ 2 + x n)
    (hout : x 0 ∉ Icc (-1 : ℝ) 0) : Tendsto x atTop atTop := by
  by_cases hp : 0 < x 0
  · exact quadratic_recursion_escape_pos h hp
  have hm : x 0 < -1 := lt_of_not_ge fun hn ↦ hout ⟨hn, le_of_not_gt hp⟩
  have hp₁ : 0 < x 1 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, h 0]
    nlinarith [mul_pos_of_neg_of_neg (lt_trans hm (by norm_num : (-1 : ℝ) < 0))
      (show x 0 + 1 < 0 by linarith)]
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply quadratic_recursion_escape_pos (x := fun k ↦ x (k + 1)) _ hp₁
  intro n
  exact h (n + 1)

/-- **Finite limits of the iterates of a quadratic map.** For a real sequence
$(x_n)_{n\ge0}$ satisfying $x_{n+1}=x_n^2+x_n$ at every index, and a real $b$, one has
$x_n\to b$ if and only if $-1\le x_0\le0$ and $b=0$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.2, Exercise 2.2.14, p. 72,
https://www.jirka.org/ra/. -/
theorem quadratic_recursion_tendsto_iff (h : ∀ n, x (n + 1) = x n ^ 2 + x n) {b : ℝ} :
    Tendsto x atTop (𝓝 b) ↔ x 0 ∈ Icc (-1 : ℝ) 0 ∧ b = 0 := by
  have fixed {b : ℝ} (hb : Tendsto x atTop (𝓝 b)) : b = 0 := by
    have hh := (hb.pow 2).add hb
    have ht := (tendsto_add_atTop_iff_nat 1).mpr hb
    have he : b ^ 2 + b = b := tendsto_nhds_unique hh (by simpa only [h] using ht)
    nlinarith
  constructor
  · intro hb
    refine ⟨?_, fixed hb⟩
    by_contra hout
    exact not_tendsto_atTop_of_tendsto_nhds hb (quadratic_recursion_tendsto_atTop h hout)
  · rintro ⟨hi, rfl⟩
    have hb (n : ℕ) : x n ≤ 0 := by
      induction n with
      | zero => exact hi.2
      | succ n ih =>
        have hlo := monotone_quadratic_recursion h (Nat.zero_le n)
        have hp := mul_nonpos_of_nonpos_of_nonneg ih (show 0 ≤ x n + 1 by linarith [hi.1])
        rw [h]
        nlinarith
    have hs : BddAbove (range x) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hb n⟩
    have ht := tendsto_atTop_ciSup (monotone_quadratic_recursion h) hs
    simpa only [fixed ht] using ht

end Real
