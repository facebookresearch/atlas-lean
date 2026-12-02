/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import MathlibExt.Analysis.Ramanujan.HalfParameterPiSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Central-binomial forms of two reciprocal-π series -/

namespace MathlibExt.Analysis.Ramanujan

open HalfParameter Finset

private theorem half_mul_four_pow (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) * 4 ^ n = (n.centralBinom : ℝ) * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : ((n + 1 : ℕ) : ℝ) * ((n + 1).centralBinom : ℝ) =
        2 * (2 * n + 1) * (n.centralBinom : ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ]
    push_cast at hc ⊢
    linear_combination 2 * (2 * n + 1) * ih - n.factorial * hc

/-- Ramanujan's equation (28): the series with terms $(6n+1)\binom{2n}{n}^3/256^n$,
starting at $n=0$, converges to $4/\pi$.

Source: S. Ramanujan, *Modular equations and approximations to π* (1914), equation (28). -/
public theorem hasSum_centralBinom_cube_div_256 :
    HasSum (fun n : ℕ => (6 * n + 1 : ℝ) * (n.centralBinom : ℝ) ^ 3 / 256 ^ n) (4 / Real.pi) := by
  apply ramanujan_first_pi_series.congr_fun
  intro n
  have h := half_mul_four_pow n
  have hp : (256 : ℝ) ^ n = (4 ^ n) ^ 3 * 4 ^ n := by
    rw [← pow_mul, ← pow_add, show n * 3 + n = 4 * n by omega, pow_mul]; norm_num
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [hp, (eq_div_iff (by positivity : (4 : ℝ) ^ n ≠ 0)).2 h]
  field_simp

/-- The alternating companion series with terms $(-1)^n(6n+1)\binom{2n}{n}^3/512^n$,
starting at $n=0$, converges to $2\sqrt{2}/\pi$. -/
public theorem hasSum_centralBinom_cube_div_neg512 :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (6 * n + 1) * (n.centralBinom : ℝ) ^ 3 / 512 ^ n)
      (2 * Real.sqrt 2 / Real.pi) := by
  apply ramanujan_pi_series.congr_fun
  intro n
  have h := half_mul_four_pow n
  have hp : (512 : ℝ) ^ n = (4 ^ n) ^ 3 * 8 ^ n := by
    rw [show (512 : ℝ) = 4 ^ 3 * 8 by norm_num, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [hp, (eq_div_iff (by positivity : (4 : ℝ) ^ n ≠ 0)).2 h]
  field_simp

end MathlibExt.Analysis.Ramanujan
