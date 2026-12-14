/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def bits {n} (S : Finset (Fin n)) : BoolCube n := fun i => decide (i ∉ S)
private lemma avgChar {n} (T : Finset (Fin n)) :
    (𝔼 Y : Finset (Fin n), cubeChi n T (bits Y)) = if T = ∅ then 1 else 0 := by
  let e : Finset (Fin n) ≃ BoolCube n :=
    { toFun := bits
      invFun := fun x => univ.filter (fun i => x i = false)
      left_inv := by intro u; ext i; simp [bits]
      right_inv := by intro x; funext i; cases h : x i <;> simp [bits,h] }
  rw [Fintype.expect_equiv e (fun Y => cubeChi n T (bits Y)) (cubeChi n T) (fun _ => rfl),
    Fintype.expect_eq_sum_div_card,
    sum_cubeChi_eq_ite]; by_cases h : T = ∅ <;> simp [BoolCube,h]

/-- **Small parity bias does not fool inner product modulo two.** Take two $n$-bit inputs
with $n>0$ and retain just those pairs whose binary inner product is one. The uniform law on
these pairs has bias $1/(2^n-1)$ in absolute value on every nonconstant parity. The quadratic
itself is one with certainty instead of with its uniform probability $(1-2^{-n})/2$.
The support of the second input indexes its bits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.3, Proposition 6.29, p. 152, and §6.5, Example 6.47, p. 160.
The exact finite bias and uniform acceptance sharpen the estimates in Example 6.47. -/
theorem small_bias_quadratic_counterexample {n : ℕ} (hn : 0 < n) :
    let ip := fun (x : BoolCube n) (Y : Finset (Fin n)) => cubeChi n Y x
    let one := fun x Y => if ip x Y = -1 then (1 : ℝ) else 0
    let N := (2 : ℝ)^n
    let φ := fun x Y => (2 * N / (N - 1)) * one x Y
    (𝔼 Y, 𝔼 x, one x Y) = (1 - 1/N)/2 ∧ (𝔼 Y, 𝔼 x, φ x Y) = 1 ∧
      (𝔼 Y, 𝔼 x, φ x Y * one x Y) = 1 ∧
      ∀ S T : Finset (Fin n), (S ≠ ∅ ∨ T ≠ ∅) →
        |𝔼 Y, 𝔼 x, φ x Y * (cubeChi n S x * cubeChi n T (fun i => decide (i ∉ Y)))| = 1/(N-1) := by
  intro ip one N φ
  have big : 1 < N := one_lt_pow₀ (by norm_num) hn.ne'
  have nz : N ≠ 0 := by linarith
  have nz' : N - 1 ≠ 0 := by linarith
  have oneEq (x Y) : one x Y = (1 - ip x Y) / 2 := by
    rcases cubeChi_eq_one_or_neg_one Y x with h|h <;> norm_num [one,ip,h]
  have kr (Y S : Finset (Fin n)) : (𝔼 x, ip x Y * cubeChi n S x) = if Y = S then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card]; dsimp only [ip]; rw [sum_cubeChi_mul_cubeChi_eq_ite]
    by_cases e : Y = S <;> simp [BoolCube,e]
  have chr S : (𝔼 x : BoolCube n, cubeChi n S x) = if S = ∅ then 1 else 0 := by
    simpa [ip,eq_comm] using kr ∅ S
  have raw : (𝔼 Y, 𝔼 x, ip x Y) = 1/N := by
    simp_rw [show ∀ Y, (𝔼 x, ip x Y) = _ from chr,Fintype.expect_eq_sum_div_card]; simp [N]
  have uniform : (𝔼 Y, 𝔼 x, one x Y) = (1 - 1/N)/2 := by
    simp only [oneEq, ← expect_div,expect_sub_distrib,Fintype.expect_const,raw]
  have norm : (𝔼 Y, 𝔼 x, φ x Y) = 1 := by simp only [φ, ← mul_expect,uniform]; field_simp
  refine ⟨uniform,norm,?_,?_⟩
  · have idem (x Y) : φ x Y * one x Y = φ x Y := by dsimp [φ,one]; split <;> simp
    simpa only [idem] using norm
  · intro S T ne
    let g (Y : Finset (Fin n)) := cubeChi n T (bits Y)
    have e (Y x) : φ x Y * (cubeChi n S x * g Y) = (N/(N-1)) *
        ((cubeChi n S x - ip x Y * cubeChi n S x) * g Y) := by dsimp only [φ]; rw [oneEq]; ring
    have flat : (𝔼 Y, (if Y = S then (1 : ℝ) else 0) * g Y) = g S / N := by
      rw [Fintype.expect_eq_sum_div_card]; simp [ite_mul,N]
    have baseline : (𝔼 Y, (if S = ∅ then (1 : ℝ) else 0) * g Y) = 0 := by
      rw [← mul_expect]; change _ * (𝔼 Y, cubeChi n T (bits Y)) = 0
      rw [avgChar]; rcases ne with h|h <;> simp [h]
    change |𝔼 Y, 𝔼 x, φ x Y * (cubeChi n S x * g Y)| = _
    simp only [e, ← mul_expect, ← expect_mul,expect_sub_distrib,chr,kr]
    simp_rw [sub_mul,expect_sub_distrib,baseline,flat]
    have normg : |g S| = 1 := by
      rcases cubeChi_eq_one_or_neg_one T (bits S) with h|h <;> simp [g,h]
    simp only [zero_sub,abs_mul,abs_neg,abs_div,normg,abs_of_pos (sub_pos.mpr big),
      abs_of_pos (by linarith : 0 < N)]
    field_simp

end BooleanCube
