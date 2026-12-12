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
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Derivative of the Boolean noise test.**
For a real table on the uniform $n$-bit sign cube, the derivative of noise stability at
$r$ is the sum over coordinates $i$ and frequencies $S$ containing $i$ of
$r^{\max\{|S|-1,0\}}\widehat f(S)^2$. At zero this is singleton Fourier weight, and at
one it is total influence. Thus for sign-valued tables the disagreement probability at
flip rate $t$, written $(1-\operatorname{Stab}_{1-2t}(f))/2$, has derivative at zero
equal to total influence. Derivatives are of the polynomial extensions, so endpoints
also give the corresponding one-sided rates of change.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 2.51, p. 56, gives the endpoint derivatives; Fact 2.53 and
Definition 2.52, p. 57, identify the derivative with stable influence in the noise-parameter
range. The derivative identity for the entire real polynomial extension is proved here. -/
theorem noise_test_derivative {n : ℕ} (f : BoolCube n → ℝ) :
    let J := fun r : ℝ => ∑ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S,
      r^(S.card-1)*boolFourierCoeff n f S^2
    (∀ r, HasDerivAt (fun t => boolNoiseStab t f) (J r) r) ∧
      deriv (fun t => boolNoiseStab t f) 0 = ∑ S : Finset (Fin n) with S.card=1,
        boolFourierCoeff n f S^2 ∧
      deriv (fun t => boolNoiseStab t f) 1 = boolTotalInfluence f ∧
      HasDerivAt (fun t => (1-boolNoiseStab (1-2*t) f)/2) (boolTotalInfluence f) 0 := by
  classical
  intro J; let c := boolFourierCoeff n f
  have group r : J r = ∑ S, (S.card:ℝ)*r^(S.card-1)*c S^2 := by
    dsimp only [J,c]; simp_rw [sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro S _
    rw [← sum_filter]; simp [mul_assoc]
  have h r : HasDerivAt (fun t => boolNoiseStab t f) (J r) r := by
    rw [group]; simp_rw [boolNoiseStab_eq_sum]; exact HasDerivAt.fun_sum (fun S _ =>
      (hasDerivAt_pow S.card r).mul_const (c S^2))
  have zero : J 0 = ∑ S : Finset (Fin n) with S.card=1,c S^2 := by
    rw [group,sum_filter]; apply sum_congr rfl; intro S _
    rcases Nat.lt_trichotomy S.card 1 with z|e|l
    · simp [show S.card=0 by omega]
    · simp [e]
    · simp [show S.card-1≠0 by omega,l.ne']
  have one : J 1 = boolTotalInfluence f := by
    rw [group,boolTotalInfluence_eq_sum_card_mul_sq]; simp [c]
  refine ⟨h,(h 0).deriv.trans zero,(h 1).deriv.trans one,?_⟩
  have lin : HasDerivAt (fun t : ℝ => 1-2*t) (-2) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul 2 |>.const_sub 1
  have comp := ((h (1-2*(0:ℝ))).comp 0 lin).const_sub 1 |>.div_const 2
  simpa [Function.comp_def,one] using comp

end BooleanCube
