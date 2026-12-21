/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

private lemma odd_coeff_zero {n : ℕ} (f : BoolCube n → ℝ) (h : ∀ x, f (fun i => !(x i)) = f x)
    (S : Finset (Fin n)) (odd : Odd S.card) : boolFourierCoeff n f S = 0 := by
  let e : BoolCube n ≃ BoolCube n := ⟨fun x i => !(x i), fun x i => !(x i),
    by intro x; funext i; simp, by intro x; funext i; simp⟩
  have ec x : cubeChi n S (e x) = -cubeChi n S x := by
    change (∏ i ∈ S, cubeVal (!(x i))) = -∏ i ∈ S, cubeVal (x i)
    simp only [cubeVal_not, prod_neg, odd.neg_one_pow, neg_one_mul]
  have eh x : f (e x) = f x := h x
  have t := Fintype.expect_equiv e (fun x => f (e x) * cubeChi n S (e x))
    (fun x => f x * cubeChi n S x) (fun _ => rfl)
  simp_rw [eh, ec, mul_neg, expect_neg_distrib] at t
  rw [boolFourierCoeff_eq_expect]; linarith

/-- **Even scores have a quantitative remainder in the cube Poincaré inequality.**
Let $f : \{-1, 1\}^n \to \mathbb{R}$ be a function on the Boolean cube that is unchanged when
every coordinate is negated at once, $f(-x) = f(x)$. Expectations $\mathbb{E}_x$ are uniform
averages over the $2^n$ points of the cube; $\hat f(S) = \mathbb{E}_x[f(x) \chi_S(x)]$ with
$\chi_S(x) = \prod_{i \in S} x_i$ is the Fourier coefficient at $S \subseteq \{0, \dots, n-1\}$;
$\mathrm{Var}[f] = \mathbb{E}_x[(f(x) - \mathbb{E}_y[f(y)])^2]$ is the variance; and
$I[f] = \sum_i \mathrm{Inf}_i[f]$ is the total influence, with
$\mathrm{Inf}_i[f] = \mathbb{E}_x[((f(x) - f(x^{\oplus i})) / 2)^2]$, where $x^{\oplus i}$ is $x$
with its $i$-th coordinate flipped. Let $D = I[f] - 2 \mathrm{Var}[f]$. Then:
1. $D = \sum_{|S| > 2} (|S| - 2) \hat f(S)^2$;
2. the mass above degree two is at most half of $D$: $2 \sum_{|S| > 2} \hat f(S)^2 \le D$; in
   particular $D \ge 0$, which is the improved Poincaré inequality $\mathrm{Var}[f] \le I[f] / 2$;
3. equality in the improved Poincaré inequality, $\mathrm{Var}[f] = I[f] / 2$ (that is, $D = 0$),
   holds exactly when $\hat f(S) = 0$ for every $S$ with $|S| > 2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.28, p. 63, which asks for the factor one-half in the Poincaré
bound for even real cube functions. The exact weighted remainder, its control of all mass above
degree two, and the equality criterion are proved here. -/
theorem even_cube_poincare_remainder {n : ℕ} (f : BoolCube n → ℝ)
    (h : ∀ x, f (fun i => !(x i)) = f x) :
    let c := boolFourierCoeff n f
    let high := (univ : Finset (Finset (Fin n))).filter fun S => 2 < S.card
    let D := boolTotalInfluence f - 2 * boolVariance f
    D = ∑ S ∈ high, ((S.card : ℝ) - 2) * c S ^ 2 ∧ 2 * (∑ S ∈ high, c S ^ 2) ≤ D ∧
      (D = 0 ↔ ∀ S, 2 < S.card → c S = 0) := by
  classical
  intro c high D
  have odd S (ho : Odd S.card) : c S = 0 := odd_coeff_zero f h S ho
  have formula : D = ∑ S ∈ high, ((S.card : ℝ) - 2) * c S ^ 2 := by
    dsimp only [D,high]; rw [boolTotalInfluence_eq_sum_card_mul_sq, boolVariance_eq_sum_sq,
      sum_filter, mul_sum, ← sum_sub_distrib, sum_filter]; apply sum_congr rfl; intro S _
    change (S.card : ℝ) * c S ^ 2 - 2 * (if S.Nonempty then c S ^ 2 else 0) = _
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp
    · rw [ite_eq_left hne]; split_ifs with sz
      · ring
      · have low : S.card = 1 ∨ S.card = 2 := by have := hne.card_pos; omega
        rcases low with e|e
        · simp [odd S (e ▸ odd_one)]
        · norm_num [e]
  have weight S (hs : S ∈ high) : 0 ≤ ((S.card : ℝ)-2) * c S ^ 2 := by
    have sc : 2 < S.card := (mem_filter.mp hs).2
    have : (2 : ℝ) < S.card := by exact_mod_cast sc
    positivity
  refine ⟨formula, ?_, ?_⟩
  · rw [formula,mul_sum]; apply sum_le_sum; intro S hs
    have sc : 2 < S.card := (mem_filter.mp hs).2
    by_cases three : S.card = 3
    · simp [odd S (three ▸ (by decide : Odd 3))]
    · have four : 4 ≤ S.card := by omega
      have : (4 : ℝ) ≤ S.card := by exact_mod_cast four
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · rw [formula,sum_eq_zero_iff_of_nonneg weight]; constructor
    · intro van S sz
      have hc : (2 : ℝ) < S.card := by exact_mod_cast sz
      have zero := van S (mem_filter.mpr ⟨mem_univ _, sz⟩)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hc.ne'))
    · intro van S hs; simp [van S (mem_filter.mp hs).2]

end BooleanCube
