/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic error reduction under concatenation

Given a quadratic upper bound on the error after one level of concatenation, iteration
squares the scaled error at each level. This is the arithmetic step in Ronald de Wolf,
*Quantum Computing: Lecture Notes*, §21.6, https://arxiv.org/abs/1907.09415v6.
No noise model or one-level error estimate is assumed beyond the stated recurrence.
-/

namespace MathlibExt.QuantumInformation

/-- For $0 < c$, the error after `k` levels is at most $(c \, p(0))^{2^k} / c$ when every level has
nonnegative error and the next error is at most `c` times the square of the last. -/
public theorem concatenatedError_le {c : ℝ} (hc : 0 < c) {p : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hstep : ∀ j, p (j + 1) ≤ c * p j ^ 2) (k : ℕ) :
    p k ≤ (c * p 0) ^ (2 ^ k) / c := by
  apply (le_div_iff₀ hc).2
  rw [mul_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      c * p (k + 1) ≤ c * (c * p k ^ 2) := mul_le_mul_of_nonneg_left (hstep k) hc.le
      _ = (c * p k) ^ 2 := by ring
      _ ≤ ((c * p 0) ^ (2 ^ k)) ^ 2 := by gcongr; exact mul_nonneg hc.le (hp k)
      _ = (c * p 0) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ 2 k]

/-- Below threshold, the target error is reached after the stated number of levels: if $0 < c$,
every level has nonnegative error, the next error is at most `c` times the square of the last,
$0 < c \, p(0) < 1$ and $0 < c \, \varepsilon < 1$, then $p(k) \le \varepsilon$ whenever
$\log_2\bigl(\log(c \, \varepsilon) / \log(c \, p(0))\bigr) \le k$. The logarithmic expression is
used only when both scaled errors are strictly between zero and one, so both logarithms are
negative. -/
public theorem concatenatedError_le_of_depth {c ε : ℝ} (hc : 0 < c) {p : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hstep : ∀ j, p (j + 1) ≤ c * p j ^ 2)
    (hp₀ : 0 < c * p 0) (hp₁ : c * p 0 < 1) (hε₀ : 0 < c * ε) (hε₁ : c * ε < 1)
    {k : ℕ} (hk : Real.logb 2 (Real.log (c * ε) / Real.log (c * p 0)) ≤ k) : p k ≤ ε := by
  have hlog := Real.log_neg hp₀ hp₁
  have hratio := div_pos_of_neg_of_neg (Real.log_neg hε₀ hε₁) hlog
  have hpow := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hratio).1 hk
  rw [Real.rpow_natCast] at hpow
  apply (concatenatedError_le hc hp hstep k).trans
  apply (div_le_iff₀ hc).2
  rw [mul_comm ε c, ← Real.log_le_log_iff (pow_pos hp₀ _) hε₀, Real.log_pow]
  push_cast
  exact (div_le_iff_of_neg hlog).1 hpow

open Asymptotics Filter Topology in
/-- Fix $c > 0$ and an initial error $p$ with $0 < cp < 1$. As the target $\varepsilon$ tends to
zero from above, the ceiling of $\log_2(\log(c\varepsilon)/\log(cp))$ truncated below at zero is
$O(\log\log(1/\varepsilon))$. This growth bound is derived here for the sufficient integer depth
in `concatenatedError_le_of_depth` when $0 < c\varepsilon < 1$; it does not give a lower bound
on the depth needed by a particular sequence. -/
public theorem concatenatedError_depth_isBigO {c p : ℝ} (hc : 0 < c) (hp₀ : 0 < c * p)
    (hp₁ : c * p < 1) :
    (fun ε : ℝ ↦ (⌈Real.logb 2 (Real.log (c * ε) / Real.log (c * p))⌉₊ : ℝ))
      =O[𝓝[>] 0] (fun ε : ℝ ↦ Real.log (Real.log (1 / ε))) := by
  let L := fun ε : ℝ ↦ Real.log (1 / ε)
  have hL : Tendsto L (𝓝[>] 0) atTop := by
    simpa only [L, one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  -- Scaling the target shifts the inner logarithm by a constant.
  let E := fun ε : ℝ ↦ -Real.log (c * ε)
  have hE : E ~[𝓝[>] 0] L := by
    have hconst : (fun _ : ℝ ↦ Real.log c) =o[𝓝[>] 0] L :=
      (isLittleO_const_id_atTop (Real.log c)).comp_tendsto hL
    refine (IsEquivalent.refl.sub_isLittleO hconst).congr_left ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change Real.log (1 / ε) - Real.log c = -Real.log (c * ε)
    rw [one_div, Real.log_inv, Real.log_mul hc.ne' (ne_of_gt hε)]
    ring
  let a := -Real.log (c * p)
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hp₀ hp₁)
  have htop := hE.symm.tendsto_atTop hL
  have hdepth := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    (htop.atTop_div_const ha)
  have hlog : (fun x : ℝ ↦ Real.logb 2 (x / a)) =O[atTop] Real.log := by
    simpa only [div_eq_mul_inv] using Real.isBigO_logb_mul_const_log_atTop (b := 2) a⁻¹
  simpa only [Function.comp_def, E, a, neg_div_neg_eq, L] using
    (isEquivalent_nat_ceil.comp_tendsto hdepth).isBigO.trans
      ((hlog.comp_tendsto htop).trans (hE.log hL).isBigO)

/-- If $0 < c$, every level has nonnegative error, the next error is at most `c` times the square of
the last, and $p(0) = 0$, then $p(k) = 0$ for every $k$. -/
public theorem concatenatedError_eq_zero {c : ℝ} (hc : 0 < c) {p : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hstep : ∀ j, p (j + 1) ≤ c * p j ^ 2) (h₀ : p 0 = 0)
    (k : ℕ) : p k = 0 := by
  apply le_antisymm _ (hp k)
  simpa [h₀, Nat.ne_of_gt (Nat.two_pow_pos k)] using concatenatedError_le hc hp hstep k

/-- If $0 < c$, $c\,p < 1$ and $1/c \le \varepsilon$, then $p \le \varepsilon$: at a target error at
least $1/c$, no concatenation is needed below threshold. -/
public theorem concatenatedError_initial_le {c p ε : ℝ} (hc : 0 < c) (h : c * p < 1)
    (hε : 1 / c ≤ ε) : p ≤ ε :=
  ((lt_div_iff₀ hc).2 (by simpa [mul_comm] using h)).le.trans hε

end MathlibExt.QuantumInformation
