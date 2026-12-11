/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma decay (u : ℝ) (h1 : u ≤ 1) (j : ℕ) :
    (1-u)^j * (1 + j*u) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr h1) _)).trans ih
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ) by positivity) (sq_nonneg u), sq_nonneg u]

/-- **Threshold approximation from noise sensitivity.** For a sign-valued Boolean function
$f$ and $0<\delta\le1/2$, there is a real polynomial of degree at most
$\lfloor 1/\delta\rfloor$ whose sign differs from $f$ on at most three times the
$\delta$-noise sensitivity of $f$. Here the sign at zero is $+1$; noise sensitivity is the
probability of a disagreement after each bit is independently flipped with probability $\delta$,
namely $(1-\operatorname{Stab}_{1-2\delta}(f))/2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 5.6, p. 115, gives error at most three times the noise
sensitivity at rate $0<\delta\le1/2$ and the degree bound $1/\delta$; Proposition 3.3, p. 70,
gives the spectral tail estimate. The integer-floor formulation is proved here; §5.1, p. 113,
fixes the positive tie convention. -/
theorem exists_threshold_of_noiseSensitivity {n : ℕ} (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    ∃ p : BoolCube n → ℝ, MultilinearDegreeLE n p ⌊1 / δ⌋₊ ∧
      boolDist f (fun x => if 0 ≤ p x then 1 else -1) ≤
        3 * ((1 - boolNoiseStab (1 - 2*δ) f) / 2) := by
  classical
  let a := boolFourierCoeff n f
  let d := ⌊1 / δ⌋₊
  let keep (S : Finset (Fin n)) := if S.card ≤ d then a S else 0
  let p (x) := ∑ S, keep S * cubeChi n S x
  have coeff (S) : boolFourierCoeff n p S = keep S := boolFourierCoeff_sum_mul_cubeChi keep S
  refine ⟨p, fun S hS => ?_, ?_⟩
  · change d < S.card at hS
    simp [coeff, keep, not_le.mpr hS]
  have total : (∑ S, a S ^ 2) = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have one (x) : f x ^ 2 = 1 := by rcases hf x with h | h <;> norm_num [h]
    simp [one]
  let ρ := 1-2*δ
  have hρ : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by dsimp [ρ]; linarith
  have bound (S : Finset (Fin n)) :
      (a S - keep S)^2 ≤ 3/2 * (a S^2 - ρ^S.card * a S^2) := by
    by_cases low : S.card ≤ d
    · simp only [keep, low, ite_true, sub_self, zero_pow (by decide : 2 ≠ 0)]
      have h : ρ ^ S.card ≤ 1 := pow_le_one₀ hρ hρ1
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (a S))]
    · have hi : 1 < (S.card : ℝ)*δ :=
        (div_lt_iff₀ hδ).mp (Nat.lt_of_floor_lt (lt_of_not_ge low))
      have hd := decay (2*δ) (by linarith) S.card
      change ρ^S.card * (1 + S.card * (2*δ)) ≤ 1 at hd
      have rp : 0 ≤ ρ ^ S.card := pow_nonneg hρ _
      have small : 3 * ρ ^ S.card ≤ 1 := by
        nlinarith [mul_nonneg rp (show 0 ≤ (S.card:ℝ)*δ-1 by linarith)]
      simp only [keep, low, ite_false, sub_zero]
      nlinarith [mul_nonneg (sq_nonneg (a S)) (show 0 ≤ 1-3*ρ^S.card by linarith)]
  have approx := boolDist_le_expect_sq_sub (g := p) (h := fun x => if 0 ≤ p x then 1 else -1) hf
    (fun x => by split_ifs <;> simp) (fun x => by split_ifs with hx <;> simp_all; linarith)
  refine approx.trans ?_
  rw [expect_sq_eq_sum_boolFourierCoeff_sq]
  simp_rw [boolFourierCoeff_sub, coeff]
  have B := sum_le_sum (s := univ) (fun S _ => bound S)
  rw [← mul_sum, sum_sub_distrib, total] at B
  rw [boolNoiseStab_eq_sum]
  convert B using 1; ring

end BooleanCube
