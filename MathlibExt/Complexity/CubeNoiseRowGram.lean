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

/-- **Cube-noise row overlaps factor coordinatewise, even at unequal real rates.**
On the sign cube $\{-1,1\}^n$ define $K_t(a,b)=\prod_{i<n}(1+t\,a_ib_i)$ for real $t$, and let
$Y$ be uniform. For all real $r,s$ and points $x,z$: $T_rf(x)=\mathbb E[K_r(x,Y)f(Y)]$ for every
real-valued $f$, where $T_r$ is the noise operator `boolNoiseOp` at rate $r$;
$\mathbb E[K_r(x,Y)K_s(z,Y)]=K_{rs}(x,z)$; $\mathbb E[K_r(x,Y)^2]=(1+r^2)^n$;
$\mathbb E[(K_r(x,Y)-K_r(z,Y))^2]=2\big((1+r^2)^n-K_{r^2}(x,z)\big)$; and if $r\ne0$, then
$K_r(x,\cdot)=K_r(z,\cdot)$ exactly when $x=z$. The rate is any real number, so $K_t$ can be
negative (for $n=1$ and $t=2$, opposite signs give $-1$).

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, describes the action of noise on the Walsh
expansion. The explicit row Gram matrix for two real rates, its diagonal and squared row
distances are proved here, also outside the probabilistic range. -/
theorem cube_noise_row_gram {n : ℕ} (r s : ℝ) (x z : BoolCube n) :
    let K := fun (t : ℝ) (a b : BoolCube n) => ∏ i, (1+t*cubeVal (a i)*cubeVal (b i))
    (∀ f : BoolCube n → ℝ,boolNoiseOp r f x=𝔼 y,K r x y*f y) ∧
      (𝔼 y,K r x y*K s z y)=K (r*s) x z ∧ (𝔼 y,K r x y^2)=(1+r^2)^n ∧
      (𝔼 y,(K r x y-K r z y)^2)=2*((1+r^2)^n-K (r*r) x z) ∧
      (r≠0 → (K r x=K r z ↔ x=z)) := by
  classical
  intro K
  have eval t a (f : BoolCube n → ℝ) : (𝔼 y,K t a y*f y)=boolNoiseOp t f a := by
    rw [expect_eq_sum_div_two_pow,sum_div]; dsimp only [K,boolNoiseOp]; apply sum_congr rfl
    intro y _; rw [prod_div_distrib]; simp; ring
  have expand t a y : K t a y=∑ S : Finset (Fin n), (t^S.card*cubeChi n S a)*cubeChi n S y := by
    dsimp only [K]; rw [prod_one_add,powerset_univ]; apply sum_congr rfl; intro S _
    simp [cubeChi,prod_mul_distrib]
  have coeff t a S : boolFourierCoeff n (K t a) S=t^S.card*cubeChi n S a := by
    rw [funext (expand t a),boolFourierCoeff_sum_mul_cubeChi]
  have overlap p q a b : (𝔼 y,K p a y*K q b y)=K (p*q) a b := by
    rw [expect_mul_eq_sum_boolFourierCoeff_mul,expand]; simp_rw [coeff,mul_pow]
    apply sum_congr rfl; intro S _; ring
  have diag t a : (𝔼 y,K t a y^2)=(1+t^2)^n := by
    simp_rw [sq]
    rw [overlap]; dsimp only [K]; simp_rw [mul_assoc (t*t),cubeVal_mul_self,mul_one]; simp
  refine ⟨fun f => (eval ..).symm,overlap ..,diag ..,?_,?_⟩
  · simp_rw [sub_sq,expect_add_distrib,expect_sub_distrib,mul_assoc,←mul_expect,overlap,diag]; ring
  · intro hr; refine ⟨fun h => ?_,fun h => by rw [h]⟩; funext i
    have e := congrArg (fun F => boolFourierCoeff n F {i}) h
    simp only [coeff,card_singleton,pow_one,cubeChi_singleton] at e
    have v := mul_left_cancel₀ hr e
    cases a : x i <;> cases b : z i <;> first | rfl | norm_num [a,b] at v

end BooleanCube
