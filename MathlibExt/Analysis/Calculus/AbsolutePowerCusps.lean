/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-! # Finite differentiability of absolute powers -/

public section

open Filter
open scoped Topology

namespace Real

private def cuspTerm (n : ℕ) (x : ℝ) := x ^ n * |x|

private lemma hasDerivAt_cuspTerm_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (cuspTerm (n + 1)) ((n + 2 : ℝ) * cuspTerm n x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · convert (hasDerivAt_pow (n + 1) x).fun_mul (hasDerivAt_abs_neg hx) using 1
    · rfl
    · simp [cuspTerm, abs_of_neg hx, pow_succ]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Continuous (cuspTerm n) := (continuous_pow n).mul continuous_abs
    simp only [cuspTerm, abs_zero, mul_zero, zero_add, sub_zero, smul_eq_mul]
    have hz : cuspTerm n 0 = 0 := by simp [cuspTerm]
    apply (show Tendsto (cuspTerm n) (𝓝[≠] 0) (𝓝 0) from by
      simpa only [hz] using (h.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    dsimp only [cuspTerm]
    rw [pow_succ]; field_simp
  · convert (hasDerivAt_pow (n + 1) x).fun_mul (hasDerivAt_abs_pos hx) using 1
    · rfl
    · simp [cuspTerm, abs_of_pos hx, pow_succ]; ring

private lemma deriv_cuspTerm (n : ℕ) :
    deriv (cuspTerm (n + 1)) = fun x => (n + 2 : ℝ) * cuspTerm n x :=
  funext fun x => (hasDerivAt_cuspTerm_succ n x).deriv

private lemma contDiff_cuspTerm (n : ℕ) : ContDiff ℝ n (cuspTerm n) := by
  induction n with
  | zero => exact contDiff_zero.mpr ((continuous_pow 0).mul continuous_abs)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_cuspTerm_succ n x).differentiableAt, by simp, ?_⟩
    rw [deriv_cuspTerm]; exact contDiff_const.mul ih

private lemma jet_cuspTerm (m k : ℕ) (x : ℝ) :
    iteratedDeriv k (cuspTerm (m + k)) x = ((m + k + 1).descFactorial k : ℝ) * cuspTerm m x := by
  induction k with
  | zero => simp
  | succ k ih =>
    change iteratedDeriv (k + 1) (cuspTerm ((m + k) + 1)) x =
      (((m + k + 1 + 1).descFactorial (k + 1) : ℕ) : ℝ) * cuspTerm m x
    rw [iteratedDeriv_succ', deriv_cuspTerm, iteratedDeriv_const_mul_field, ih,
      Nat.succ_descFactorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma odd_abs_eq_term (m : ℕ) : (fun x : ℝ => |x| ^ (2 * m + 1)) = cuspTerm (2 * m) := by
  ext x
  rw [pow_succ, (even_two_mul m).pow_abs x]; rfl

/-- **Derivatives below the cusp order of an odd absolute power.** For natural numbers $m,k$
with $k\le 2m$, the $k$th derivative of $x\mapsto |x|^{2m+1}$ at any real $x$ is
$(2m+1)(2m)\cdots(2m+2-k)\,x^{2m-k}|x|$, with empty product one.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §4.3, Exercise 4.3.3,
p. 174, asks for the first two derivatives of the absolute cube. Their values are computed
here; the formula for every odd exponent is derived here. -/
theorem iteratedDeriv_odd_abs_pow (m k : ℕ) (hk : k ≤ 2 * m) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => |y| ^ (2 * m + 1)) x =
      ((2 * m + 1).descFactorial k : ℝ) * (x ^ (2 * m - k) * |x|) := by
  rw [odd_abs_eq_term]
  simpa only [Nat.sub_add_cancel hk, cuspTerm] using jet_cuspTerm (2 * m - k) k x

/-- **The next derivative of an odd absolute power fails at zero.** For every natural $m$,
the derivative of order $2m$ of the real function $x\mapsto|x|^{2m+1}$ is not differentiable
at the origin.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §4.3, Exercise 4.3.3, p. 174, for the failure of the third derivative of the absolute
cube at zero. The claim for all odd powers is derived here. -/
theorem not_differentiableAt_critical_odd_abs_pow (m : ℕ) :
    ¬ DifferentiableAt ℝ (iteratedDeriv (2 * m) (fun y : ℝ => |y| ^ (2 * m + 1))) 0 := by
  intro hd
  let c : ℝ := ((2 * m + 1).descFactorial (2 * m) : ℝ)
  have hc : c ≠ 0 := by
    apply ne_of_gt
    dsimp only [c]
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.le_succ (2 * m))
  have he : iteratedDeriv (2 * m) (fun y : ℝ => |y| ^ (2 * m + 1)) = fun x => c * |x| := by
    ext x; simpa [c] using iteratedDeriv_odd_abs_pow m (2 * m) le_rfl x
  rw [he] at hd
  exact not_differentiableAt_abs_zero (by simpa [← mul_assoc, hc] using hd.const_mul c⁻¹)

/-- **Smoothness threshold for absolute powers on the line.** For natural numbers $n,k$, the
real function $x\mapsto |x|^n$ is $k$ times continuously differentiable on the whole line
exactly when $n$ is even or $k<n$.

Source: derived here from the absolute-power example posed in Jiří Lebl,
[*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §4.3, Exercise 4.3.3, p. 174.
The exercise concerns only the cubic; it does not state the parity criterion. -/
theorem contDiff_abs_pow_iff (n k : ℕ) :
    ContDiff ℝ k (fun x : ℝ => |x| ^ n) ↔ Even n ∨ k < n := by
  rcases Nat.even_or_odd n with he | ho
  · simp only [he.pow_abs, he, true_or, iff_true]
    exact contDiff_id.pow n
  · obtain ⟨m, rfl⟩ := ho.exists_bit1
    have hne : ¬ Even (2 * m + 1) := by simp
    simp only [hne, false_or]
    constructor
    · intro h
      by_contra! hk
      have hdiff := (h.differentiable_iteratedDeriv (2 * m) (by exact_mod_cast
        (show 2 * m < k by omega))) 0
      exact not_differentiableAt_critical_odd_abs_pow m hdiff
    · intro hk
      rw [odd_abs_eq_term]
      exact (contDiff_cuspTerm (2 * m)).of_le (by exact_mod_cast (show k ≤ 2 * m by omega))

end Real
