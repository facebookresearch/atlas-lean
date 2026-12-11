/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Classical in
/-- **A minimum-energy parity interpolant at one input.**
Fix a point $a$ of the uniform $n$-bit sign cube and a nonempty finite family $F$ of
frequencies. Average the parities in $F$ after signing each so it equals one at $a$.
The resulting kernel $K_a$ satisfies $K_a(a)=1$. Away from $a$ its total squared value
is $2^n/|F|-1$. More precisely, for any real $g$ supported in Fourier space on $F$ with
$g(a)=1$, its mean square is $1/|F|+\mathbb E[(g-K_a)^2]$. Thus the kernel is the unique
minimum-energy interpolant, without any condition on the levels represented in $F$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 5.15(a–c), pp. 135–136, defines the signed parity kernel and asks
for its normalization and energy in a probabilistic approximation argument. Parseval is in
§1.3, pp. 24–25. The minimum-energy characterization and its equality conditions are proved
here. -/
theorem parity_spike_kernel {n : ℕ} (F : Finset (Finset (Fin n))) (someF : F.Nonempty)
    (a : BoolCube n) :
    let K := fun x : BoolCube n => (∑ S ∈ F, cubeChi n S a*cubeChi n S x)/(F.card:ℝ)
    K a=1 ∧ (∑ x ∈ univ.erase a, K x^2) = (2:ℝ)^n/F.card-1 ∧
      ∀ g : BoolCube n → ℝ, (∀ S ∉ F, boolFourierCoeff n g S=0) → g a=1 →
        (𝔼 x, g x^2) = 1/(F.card:ℝ) + 𝔼 x, (g x-K x)^2 := by
  classical
  intro K
  let c : ℝ := F.card
  have cp : c ≠ 0 := by dsimp [c]; exact_mod_cast someF.card_pos.ne'
  have diag : K a=1 := by simp [K,cp,c]
  have coef S : boolFourierCoeff n K S = if S ∈ F then cubeChi n S a/c else 0 := by
    let α T := if T ∈ F then cubeChi n T a/c else 0
    have repr : K = fun x => ∑ T, α T*cubeChi n T x := by
      funext x; dsimp [K,α]
      simp only [ite_mul,zero_mul, ← sum_filter,filter_mem_eq_inter,univ_inter]
      simp only [div_eq_mul_inv,sum_mul,c]; apply sum_congr rfl; intros; ring
    rw [repr,boolFourierCoeff_sum_mul_cubeChi]
  have inner (g : BoolCube n → ℝ) (support : ∀ S ∉ F, boolFourierCoeff n g S=0) :
      (𝔼 x, g x*K x) = g a/c := by
    rw [expect_mul_eq_sum_boolFourierCoeff_mul, ← sum_boolFourierCoeff_mul_cubeChi g a]
    simp_rw [coef,mul_ite,mul_zero]; rw [← sum_filter]; simp only [filter_mem_eq_inter,univ_inter]
    rw [← sum_subset (subset_univ F) (fun S _ h => by simp [support S h])]
    simp_rw [mul_div_assoc']; simp [div_eq_mul_inv,sum_mul]
  have en : (𝔼 x, K x^2) = 1/c := by
    simpa only [sq,diag] using inner K (fun S h => by simp [coef,h])
  have total : ∑ x, K x^2 = (2:ℝ)^n/c := by
    rw [expect_eq_sum_div_two_pow] at en
    have e := (div_eq_iff (by positivity)).mp en; simpa [BoolCube,div_eq_mul_inv,mul_comm] using e
  refine ⟨diag,?_,fun g hs value => ?_⟩
  · rw [← add_sum_erase univ (fun x => K x^2) (mem_univ a),diag] at total; linarith
  · have mixed := inner g hs; rw [value] at mixed
    have expand x : (g x-K x)^2 = g x^2 - 2*(g x*K x) + K x^2 := by ring
    simp only [expand,expect_add_distrib,expect_sub_distrib,en, ← mul_expect,mixed]
    change _ = 1/c + _; ring

end BooleanCube
