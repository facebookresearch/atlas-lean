/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Independent jumps along prescribed cube directions have explicit exponential multipliers.**
Take a finite list of cube directions $z$, each with a rate $w\ge0$. At time $t\ge0$, jump by
each direction $z$ independently with probability $(1-e^{-2wt})/2$, and let $K_t$ be the
resulting expectation operator; for $t\ge0$ it preserves nonnegativity. The same weighted formula
defines $K_t$ for every real $t$. For all real $t,u$ it preserves constants, has Fourier
multiplier $\exp(-t\sum w(1-\chi_S(z)))$ at frequency $S$, and satisfies $K_0 f=f$ and
$K_t(K_u f)=K_{t+u}f$. The probabilistic interpretation and preservation of nonnegativity are
for $t\ge0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, identifies the Fourier coefficients of a cube
convolution with coefficient products; Fact 3.25, p. 78, gives the signs under translation. The
finite independent jump-direction semigroup with nonnegative rates, its explicit exponential
multipliers and commutation in time are proved here. -/
theorem finite_cube_jump_semigroup {n : ℕ} (dirs : List (BoolCube n × ℝ))
    (rates : ∀ d ∈ dirs, 0 ≤ d.2) :
    let step := fun (t : ℝ) (d : BoolCube n × ℝ) (g : BoolCube n → ℝ) x =>
      (1+exp (-2*d.2*t))/2*g x+(1-exp (-2*d.2*t))/2*g (cubeMul x d.1)
    let K := fun t (g : BoolCube n → ℝ) => dirs.foldr (step t) g
    let rateSum := fun S => (dirs.map (fun d => d.2*(1-cubeChi n S d.1))).sum
    (∀ t g S,boolFourierCoeff n (K t g) S=exp (-t*rateSum S)*boolFourierCoeff n g S) ∧
      (∀ t c,K t (fun _ => c)=fun _ => c) ∧ (∀ t,0≤t → ∀ g,(∀ x,0≤g x) → ∀ x,0≤K t g x) ∧
      (∀ f,K 0 f=f) ∧ ∀ t u f,K t (K u f)=K (t+u) f := by
  classical
  intro step K rateSum
  have trans g S z : boolFourierCoeff n (fun x => g (cubeMul x z)) S=
      boolFourierCoeff n g S*cubeChi n S z := by
    simp_rw [boolFourierCoeff_eq_expect]
    rw [←expect_comp_cubeMul (fun x => g (cubeMul x z)*cubeChi n S x) z]
    simp_rw [cubeMul_cubeMul_self,cubeChi_cubeMul,←mul_assoc,←expect_mul]
  have one t d g S : boolFourierCoeff n (step t d g) S=
      exp (-t*(d.2*(1-cubeChi n S d.1)))*boolFourierCoeff n g S := by
    dsimp only [step]
    rw [boolFourierCoeff_add,boolFourierCoeff_const_mul,boolFourierCoeff_const_mul,trans]
    rcases cubeChi_eq_one_or_neg_one S d.1 with e|e <;> rw [e]
    · simp; ring
    · rw [show -t*(d.2*(1- -1))= -2*d.2*t by ring]; ring
  have spec (ds : List (BoolCube n × ℝ)) t g S : boolFourierCoeff n (ds.foldr (step t) g) S=
      exp (-t*(ds.map (fun d => d.2*(1-cubeChi n S d.1))).sum)*boolFourierCoeff n g S := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      simp only [List.foldr_cons,List.map_cons,List.sum_cons,one,ih,mul_add,exp_add]; ring
  have constant t c : K t (fun _ => c)=fun _ => c := by
    dsimp only [K]; induction dirs with
    | nil => rfl
    | cons d ds ih =>
      rw [List.foldr_cons,ih (fun z hz => rates z (by simp [hz]))]
      funext x; dsimp [step]; ring
  have pos (ds : List (BoolCube n × ℝ)) (hs : ∀ d∈ds,0≤d.2) t (ht : 0≤t) g (hg : ∀ x,0≤g x) x :
      0≤ds.foldr (step t) g x := by
    induction ds generalizing x with
    | nil => exact hg _
    | cons d ds ih =>
      have w := hs d (by simp)
      have q := exp_le_one_iff.mpr (show -2*d.2*t ≤ 0 by nlinarith only [mul_nonneg w ht])
      have tail := ih (fun z hz => hs z (by simp [hz])); dsimp [step]
      exact add_nonneg (mul_nonneg (by positivity) (tail _)) (mul_nonneg (by linarith) (tail _))
  have s t g S : boolFourierCoeff n (K t g) S=exp (-t*rateSum S)*boolFourierCoeff n g S :=
    spec dirs t g S
  refine ⟨s,constant,pos dirs rates,?_,?_⟩
  · intro f; apply boolFourierCoeff_injective; funext S; simp [s]
  · intro t u f; apply boolFourierCoeff_injective; funext S
    simp_rw [s,←mul_assoc,←exp_add]; congr 2; ring

end BooleanCube
