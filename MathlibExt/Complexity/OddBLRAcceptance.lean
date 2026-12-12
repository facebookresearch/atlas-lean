/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma triple {n : ℕ} (f g : BoolCube n → ℝ) :
    (𝔼 x, 𝔼 y, f x * (f y * g (cubeMul x y))) =
      ∑ S, boolFourierCoeff n f S ^ 2 * boolFourierCoeff n g S := by
  simp_rw [← mul_expect]
  change (𝔼 x, f x * boolConv f g x) = _
  rw [expect_mul_eq_sum_boolFourierCoeff_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [boolFourierCoeff_boolConv]; ring

private lemma reflected {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun x => f (cubeMul x (fun _ => false))) S =
      (-1)^S.card * boolFourierCoeff n f S := by
  let z : BoolCube n := fun _ => false
  have h := expect_comp_cubeMul (fun x => f x * cubeChi n S (cubeMul x z)) z
  simp only [cubeMul_cubeMul_self] at h
  change (𝔼 x, f (cubeMul x z) * cubeChi n S x) = _ at h
  rw [boolFourierCoeff_eq_expect, boolFourierCoeff_eq_expect, h]
  have hz : cubeChi n S z = (-1 : ℝ)^S.card := by simp [cubeChi,z]
  simp_rw [cubeChi_cubeMul,hz, ← mul_assoc, ← expect_mul]
  ring

/-- **Odd BLR acceptance probability.** Given a sign-valued Boolean function, independently
sample uniform inputs $x,y$ and a uniform sign $b$. Accept if $f(x)f(y)f(bxy)=b$, with products
of input vectors taken coordinatewise. The acceptance probability is one half plus half the
sum of the cubes of the odd-degree Fourier coefficients. The identity includes dimension zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §7.4, Proposition 7.46, p. 193, and equation (7.4) at zero noise, p.
194. This is the exact probability identity; no upper bound by a maximum is asserted. The
positive-dimensional test and cubic-sum identity are stated there; the zero-dimensional
endpoint is proved here. -/
theorem odd_blr_acceptance {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (𝔼 b : Bool, 𝔼 x, 𝔼 y, if f x * f y * f (cubeMul (cubeMul x y) (fun _ => b)) = cubeVal b
      then (1 : ℝ) else 0) = 1 / 2 + (1 / 2) * ∑ S with Odd S.card, boolFourierCoeff n f S ^ 3 := by
  let rev (x : BoolCube n) := f (cubeMul x (fun _ => false))
  have same (x : BoolCube n) : cubeMul x (fun _ => true) = x := by funext i; simp [cubeMul]
  have pos (x y) : (if f x * f y * f (cubeMul (cubeMul x y) (fun _ => true)) = cubeVal true
      then (1 : ℝ) else 0) = 1/2 + (1/2) * (f x * (f y * f (cubeMul x y))) := by
    rw [same]; rcases hf x with h|h <;> rcases hf y with q|q <;>
      rcases hf (cubeMul x y) with r|r <;> norm_num [h,q,r]
  have neg (x y) : (if f x * f y * f (cubeMul (cubeMul x y) (fun _ => false)) = cubeVal false
      then (1 : ℝ) else 0) = 1/2 - (1/2) * (f x * (f y * rev (cubeMul x y))) := by
    rcases hf x with h|h <;> rcases hf y with q|q <;>
      rcases hf (cubeMul (cubeMul x y) (fun _ => false)) with r|r <;> norm_num [rev,h,q,r]
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  simp only [pos,neg,expect_add_distrib,expect_sub_distrib,Fintype.expect_const, ← mul_expect]
  have conv (g : BoolCube n → ℝ) : (𝔼 x, f x * 𝔼 y, f y * g (cubeMul x y)) =
      ∑ S, boolFourierCoeff n f S ^ 2 * boolFourierCoeff n g S := by
    simpa only [← mul_expect] using triple f g
  simp_rw [conv]
  simp_rw [show ∀ S, boolFourierCoeff n rev S = _ from reflected f]
  rw [sum_filter]
  have term (S : Finset (Fin n)) : boolFourierCoeff n f S ^ 2 * boolFourierCoeff n f S -
      boolFourierCoeff n f S ^ 2 * ((-1)^S.card * boolFourierCoeff n f S) =
      2 * (if Odd S.card then boolFourierCoeff n f S ^ 3 else 0) := by
    rcases Nat.even_or_odd S.card with e | o
    · simp [e.neg_one_pow, Nat.not_odd_iff_even.mpr e]
    · simp [o.neg_one_pow,o]; ring
  have eq := sum_congr (s₁ := univ) rfl (fun S _ => term S)
  rw [sum_sub_distrib, ← mul_sum] at eq
  push_cast; linarith

end BooleanCube
