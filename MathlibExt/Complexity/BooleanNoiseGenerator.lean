/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **The infinitesimal change of a Boolean noise test is a sum of bit differences.**
At a fixed word $x$ let $L$ sum half the change from $f(x)$ to the value after flipping
one bit, with the subtraction in the order original minus flipped. The derivative of
$T_r f(x)$ at $r=1$ equals $L$; the derivative of $T_{\exp(-t)}f(x)$ at $t=0$ is $-L$.
Ordinary derivatives use the polynomial continuation in the correlation parameter.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.18, p. 62, which asks for the two parameter derivatives of
the Boolean noise operator. The polynomial continuation beyond the probabilistic interval used
for ordinary derivatives is explicit here. -/
theorem boolean_noise_generator {n : ℕ} (f : BoolCube n → ℝ) (x : BoolCube n) :
    let L := ∑ i, (f x - f (flipCoord x i)) / 2
    HasDerivAt (fun r => boolNoiseOp r f x) L 1 ∧
      HasDerivAt (fun t => boolNoiseOp (exp (-t)) f x) (-L) 0 := by
  classical
  intro L; let a S := boolFourierCoeff n f S * cubeChi n S x
  have spectral : L=∑ S : Finset (Fin n),(S.card:ℝ)*a S := by
    have term i : (f x - f (flipCoord x i))/2 = ∑ S,if i∈S then a S else 0 := by
      rw [← sum_boolFourierCoeff_mul_cubeChi f x,
        ← sum_boolFourierCoeff_mul_cubeChi f (flipCoord x i),
        ← sum_sub_distrib,sum_div]; apply sum_congr rfl; intro S _; rw [cubeChi_flipCoord]
      split_ifs <;> simp [a]
    dsimp only [L]; simp_rw [term]; rw [sum_comm]; apply sum_congr rfl; intro S _
    rw [← sum_filter]; simp
  have eq : (fun r => boolNoiseOp r f x) = fun r => ∑ S,r^S.card*a S := by
    funext r; rw [boolNoiseOp_eq_sum]; simp only [a,mul_assoc]
  have d : HasDerivAt (fun r => boolNoiseOp r f x) L 1 := by
    rw [eq,spectral]; apply HasDerivAt.fun_sum; intro S _
    simpa using (hasDerivAt_pow S.card (1:ℝ)).mul_const (a S)
  refine ⟨d,?_⟩
  have e : HasDerivAt (fun t : ℝ => exp (-t)) (-1) 0 := by simpa using (hasDerivAt_id (0:ℝ)).neg.exp
  simpa only [Function.comp_def,mul_neg_one] using
    (show HasDerivAt (fun r => boolNoiseOp r f x) L (exp (-(0:ℝ))) by simpa using d).comp 0 e

end BooleanCube
