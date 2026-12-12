/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Limits of cosines along the doubling map

The cosine of a repeatedly doubled angle can converge to one of two values, and only by
reaching that value in finitely many steps. This determines the exceptional angles and rules
out convergence of the differentiated partial sums of the corresponding sine series at any point.
-/

public section

open Filter Finset Real
open scoped Topology

namespace MathlibExt.DyadicCosine

private lemma step (x : ℝ) (n : ℕ) :
    cos (2 ^ (n + 1) * x) = 2 * cos (2 ^ n * x) ^ 2 - 1 := by
  rw [pow_succ', mul_assoc, cos_two_mul]

private lemma fixed_iff (z : ℝ) : 2 * z ^ 2 - 1 = z ↔ z = 1 ∨ z = -1 / 2 := by
  constructor
  · intro hz
    have eq : (z - 1) * (2 * z + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp eq with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- **A dyadic cosine sequence converges to a real limit only by reaching it.**
For real $x$ and $L$, the values $\cos(2^n x)$ tend to $L$ exactly when $L$ is either $1$ or
$-1/2$ and some term equals $L$.

Source: proved here. Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.4(a), p. 152,
https://www.jirka.org/ra/, asks for a dense set on which the derivatives of the dilated sines
tend to one. The full criterion for their cosine values is derived here. -/
theorem tendsto_dyadicCosine_iff (x L : ℝ) :
    Tendsto (fun n : ℕ ↦ cos (2 ^ n * x)) atTop (𝓝 L) ↔
      (L = 1 ∨ L = -1 / 2) ∧ ∃ n : ℕ, cos (2 ^ n * x) = L := by
  let u (n : ℕ) := cos (2 ^ n * x)
  have hrecur (n : ℕ) : u (n + 1) = 2 * u n ^ 2 - 1 := step x n
  change Tendsto u atTop (𝓝 L) ↔ _ ∧ ∃ n, u n = L
  constructor
  · intro hu
    have hf : 2 * L ^ 2 - 1 = L := tendsto_nhds_unique
      (((tendsto_const_nhds.mul (hu.pow 2)).sub tendsto_const_nhds).congr
        (fun n ↦ (hrecur n).symm)) (hu.comp (tendsto_add_atTop_nat 1))
    have vals := (fixed_iff L).mp hf
    refine ⟨vals, ?_⟩
    have expand : 1 < |2 * (L + L)| := by rcases vals with rfl | rfl <;> norm_num
    have ev := ((tendsto_const_nhds.mul (hu.add tendsto_const_nhds)).abs).eventually_const_le expand
    obtain ⟨N, hN⟩ := eventually_atTop.mp ev
    refine ⟨N, sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩
    have inc (n : ℕ) (hn : N ≤ n) : |u n - L| ≤ |u (n + 1) - L| := by
      have he : u (n + 1) - L = 2 * (u n + L) * (u n - L) := by rw [hrecur]; nlinarith [hf]
      rw [he, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (hN n hn)
    have hz : Tendsto (fun n ↦ |u n - L|) atTop (𝓝 0) := by simpa using (hu.sub_const L).abs
    apply le_antisymm _ (abs_nonneg _)
    apply ge_of_tendsto hz
    filter_upwards [eventually_ge_atTop N] with n hn
    exact Nat.le_induction le_rfl (fun k hk h ↦ h.trans (inc k hk)) n hn
  · rintro ⟨vals, N, hN⟩
    apply Filter.EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop N] with n hn
    exact Nat.le_induction hN (fun k _ hk ↦ by rw [hrecur, hk, (fixed_iff L).mpr vals]) n hn

/-- **The angles with convergent dyadic cosines are the dyadic thirds of a full turn.**
For real $x$, the sequence $\cos(2^n x)$ has a real limit if and only if $3\cdot 2^m x$ is
an integer multiple of $2\pi$ for some nonnegative integer $m$.

Source: proved here. Related: Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.4(a),
p. 152, https://www.jirka.org/ra/. The exercise asks for a dense set exhibiting one limit,
not an arithmetic description of every point of convergence. -/
theorem exists_tendsto_dyadicCosine_iff (x : ℝ) :
    (∃ L : ℝ, Tendsto (fun n : ℕ ↦ cos (2 ^ n * x)) atTop (𝓝 L)) ↔
      ∃ (m : ℕ) (k : ℤ), 3 * (2 ^ m * x) = k * (2 * π) := by
  constructor
  · rintro ⟨L, h⟩
    obtain ⟨vals, m, hm⟩ := (tendsto_dyadicCosine_iff x L).mp h
    have h₃ : cos (3 * (2 ^ m * x)) = 1 := by
      rw [cos_three_mul, hm]; rcases vals with rfl | rfl <;> norm_num
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h₃
    exact ⟨m, k, hk.symm⟩
  · rintro ⟨m, k, hk⟩
    have h₃ := (Real.cos_eq_one_iff _).mpr ⟨k, hk.symm⟩
    rw [cos_three_mul] at h₃
    set z := cos (2 ^ m * x)
    have e : (z - 1) * (2 * z + 1) ^ 2 = 0 := by nlinarith
    refine ⟨z, (tendsto_dyadicCosine_iff x z).mpr ⟨?_, m, rfl⟩⟩
    rcases mul_eq_zero.mp e with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · rw [sq, mul_self_eq_zero] at h
      exact Or.inr (by linarith)

private lemma deriv_term (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ sin (2 ^ n * y) / 2 ^ n) (cos (2 ^ n * x)) x := by
  have h := (((hasDerivAt_id x).const_mul ((2 : ℝ) ^ n)).sin).div_const ((2 : ℝ) ^ n)
  simpa [mul_div_cancel_right₀, pow_ne_zero] using h

/-- **The dyadic sine partial sums have nonconvergent derivatives at every real point.**
For every real $x$, the derivatives at $x$ of $\sum_{k=1}^n 2^{-k}\sin(2^k t)$ have no real
limit as $n$ tends to infinity.

Source: proved here. Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.4(b), p. 152,
https://www.jirka.org/ra/, asks for divergence of the derivatives on a dense set. The assertion
at every point is stronger. -/
theorem not_tendsto_deriv_dyadicSine_partials (x L : ℝ) :
    ¬Tendsto (fun n : ℕ ↦ deriv (fun y : ℝ ↦ ∑ k ∈ range n,
      sin (2 ^ (k + 1) * y) / 2 ^ (k + 1)) x) atTop (𝓝 L) := by
  let S (n : ℕ) := ∑ k ∈ range n, cos (2 ^ (k + 1) * x)
  have hd (n : ℕ) := (HasDerivAt.fun_sum (u := range n) (fun k _ ↦ deriv_term (k + 1) x)).deriv
  intro h
  have hS : Tendsto S atTop (𝓝 L) := h.congr hd
  have hz : Tendsto (fun n : ℕ ↦ cos (2 ^ n * (2 * x))) atTop (𝓝 0) := by
    have hdiff := (hS.comp (tendsto_add_atTop_nat 1)).sub hS
    simpa [S, Function.comp_def, sum_range_succ, pow_succ, mul_assoc] using hdiff
  have vals := ((tendsto_dyadicCosine_iff (2 * x) 0).mp hz).1
  norm_num at vals

end MathlibExt.DyadicCosine
