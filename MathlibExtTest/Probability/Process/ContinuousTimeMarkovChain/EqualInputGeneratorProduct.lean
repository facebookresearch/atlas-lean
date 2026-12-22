/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EqualInputGeneratorProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The order of two equal-input transitions matters

Each transition jumps toward a different absorbing state. At rate $\log 2$, the two orders
give different rational matrices; the effective generator of the forward order puts twice
as much weight on the second generator as on the first.
-/

open Matrix Finset NormedSpace
namespace ProbabilityTheory.EqualInputProduct.Examples
private abbrev F := Fin 2
private abbrev M := Matrix F F ℝ
private noncomputable def L := Real.log 2
private noncomputable def a : F → ℝ := ![L, 0]
private noncomputable def b : F → ℝ := ![0, L]
private noncomputable def gen (p : F → ℝ) : M := equalInput p - (∑ i, p i) • 1
private noncomputable def f (x : ℝ) := if x = 0 then 1 else (1 - Real.exp (-x)) / x
private lemma lp : 0 < L := Real.log_pos (by norm_num)
private lemma sums : (∑ i, a i) = L ∧ (∑ i, b i) = L := by simp [a, b, Fin.sum_univ_two]
private lemma nn_a (i : F) : 0 ≤ a i := by fin_cases i <;> simp [a, lp.le]
private lemma nn_b (i : F) : 0 ≤ b i := by fin_cases i <;> simp [b, lp.le]
private lemma decay : Real.exp (-L) = 1 / 2 := by
  rw [Real.exp_neg, L, Real.exp_log (by norm_num : 0 < (2 : ℝ))]; norm_num
private lemma fL : f L = 1 / (2 * L) := by
  rw [f, ite_eq_right lp.ne', decay]; field_simp; ring
private lemma weights : Real.exp (-L) * f L / f (L + L) = 2 / 3 ∧ f L / f (L + L) = 4 / 3 := by
  have plus : L + L ≠ 0 := (add_pos lp lp).ne'
  have ff : f (L + L) = (1 - (1 / 2) * (1 / 2)) / (L + L) := by
    rw [f, ite_eq_right plus, neg_add, Real.exp_add, decay]
  rw [decay, fL, ff]; constructor <;> field_simp [lp.ne'] <;> ring
private lemma unit_time (p : F → ℝ) (hp : ∑ i, p i = 1) (c : ℝ) :
    exp (equalInputRate p c) = stickyKernel p (Real.exp (-c)) := by
  simpa only [ctmcTransition, one_smul, mul_one] using ctmcTransition_equalInputRate hp c 1
private lemma transitions : exp (gen a) = !![1, 0; 1 / 2, 1 / 2] ∧
    exp (gen b) = !![1 / 2, 1 / 2; 0, 1] := by
  have ha : gen a = equalInputRate ![1, 0] L := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gen, a, equalInputRate, Fin.sum_univ_two]
  have hb : gen b = equalInputRate ![0, 1] L := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gen, b, equalInputRate, Fin.sum_univ_two]
  rw [ha, hb, unit_time _ (by simp [Fin.sum_univ_two]),
    unit_time _ (by simp [Fin.sum_univ_two]), decay]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [stickyKernel_apply]
private lemma ordered_products :
    exp (gen a) * exp (gen b) = !![1 / 2, 1 / 2; 1 / 4, 3 / 4] ∧
    exp (gen b) * exp (gen a) = !![3 / 4, 1 / 4; 1 / 2, 1 / 2] := by
  rw [transitions.1, transitions.2]; constructor <;> rw [mul_fin_two] <;> norm_num
private lemma different : exp (gen a) * exp (gen b) ≠ exp (gen b) * exp (gen a) := by
  rw [ordered_products.1, ordered_products.2]; intro eq
  have h := congrArg (fun C : M ↦ C 0 0) eq; norm_num at h
private noncomputable def R : M := (2 / 3 : ℝ) • gen a + (4 / 3 : ℝ) • gen b
example : IsRateMatrix R ∧ exp (gen a) * exp (gen b) = exp R := by
  have h := (exp_mul_exp_generator a b nn_a nn_b).2.2.2
  let c := ∑ i, a i
  let d := ∑ i, b i
  let U := (Real.exp (-d) * f c / f (c + d)) • gen a + (f d / f (c + d)) • gen b
  change IsRateMatrix U ∧ exp (gen a) * exp (gen b) = exp U at h
  simpa only [U, c, d, sums.1, sums.2, weights.1, weights.2, R] using h

-- With either input identically zero the transition product is the other transition.
example : exp (gen 0) * exp (gen b) = exp (gen b) ∧ exp (gen a) * exp (gen 0) = exp (gen a) := by
  have zero : gen 0 = 0 := by ext i j; simp [gen]
  simp [zero]

private noncomputable def effective (u v : F → ℝ) : M :=
  let c := ∑ i, u i
  let d := ∑ i, v i
  (Real.exp (-d) * f c / f (c + d)) • gen u + (f d / f (c + d)) • gen v

example : effective 0 b = gen b ∧ effective a 0 = gen a ∧ effective 0 0 = 0 := by
  have ez : gen 0 = 0 := by ext i j; simp [gen]
  have nz : f L ≠ 0 := by
    rw [fL]; exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) lp.ne')
  simp [effective, ez, sums.1, sums.2, nz]

-- Dropping the order correction gives a different transition, not just a different generator.
private lemma not_plain_sum : exp (gen a) * exp (gen b) ≠ exp (gen a + gen b) := by
  let p : F → ℝ := ![1 / 2, 1 / 2]
  have hp : ∑ i, p i = 1 := by norm_num [p, Fin.sum_univ_two]
  have he : gen a + gen b = equalInputRate p (L + L) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gen, a, b, p, equalInputRate, Fin.sum_univ_two] <;> ring
  rw [he, unit_time p hp, neg_add, Real.exp_add, decay, ordered_products.1]
  intro eq
  have entry := congrArg (fun C : M ↦ C 0 0) eq
  norm_num [p, stickyKernel_apply] at entry

end ProbabilityTheory.EqualInputProduct.Examples
