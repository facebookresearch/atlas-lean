/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset Real Filter
open scoped Topology

private noncomputable def atom (b c t : ℝ) := (1+b*t+c*t^2)*log (1+b*t+c*t^2)

private lemma jet (b c : ℝ) : iteratedDeriv 2 (atom b c) 0 = 2*c+b^2 ∧
    iteratedDeriv 3 (atom b c) 0 = 6*c*b-b^3 := by
  let q := fun t : ℝ => 1+b*t+c*t^2
  let u := fun t : ℝ => b+2*c*t
  have dq t : HasDerivAt q (u t) t := by
    have h := ((((hasDerivAt_id t).const_mul b).const_add 1).add ((hasDerivAt_pow 2 t).const_mul c))
    simpa only [q,u,Pi.add_def,id_eq,mul_one,Nat.cast_ofNat,Nat.reduceSub,pow_one,
      show c*(2*t) = 2*c*t by ring] using h
  have du t : HasDerivAt u (2*c) t := by
    simpa [u] using (((hasDerivAt_id t).const_mul (2*c)).const_add b)
  let a := fun t => u t*(1+log (q t))
  let d := fun t => 2*c*(1+log (q t))+(u t)^2/q t
  have near : ∀ᶠ t in 𝓝 0, q t ≠ 0 := (dq 0).continuousAt.eventually_ne (by simp [q])
  have first : deriv (atom b c) =ᶠ[𝓝 0] a := by
    filter_upwards [near] with t ht
    have h := ((dq t).mul ((dq t).log ht)).deriv
    change deriv (fun t => q t * log (q t)) t = _
    convert h using 1; dsimp [a]; field_simp; ring
  have second : deriv a =ᶠ[𝓝 0] d := by
    filter_upwards [near] with t ht
    have h := ((du t).mul (((dq t).log ht).const_add 1)).deriv
    change deriv (fun s => u s * (1+log (q s))) t = _
    convert h using 1; dsimp [d]; ring
  have eq2 : iteratedDeriv 2 (atom b c) =ᶠ[𝓝 0] d := by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
    exact first.deriv.trans second
  have third := ((((dq 0).log (by simp [q])).const_add 1).const_mul (2*c)).add
    (((du 0).pow 2).div (dq 0) (by simp [q]))
  refine ⟨?_, ?_⟩
  · rw [eq2.self_of_nhds]; simp [d,q,u]
  · rw [show (3:ℕ)=2+1 by decide, iteratedDeriv_succ, eq2.deriv_eq]
    change deriv (fun t => 2*c*(1+log (q t))+(u t)^2/q t) 0 = _
    convert third.deriv using 1; simp [q,u]; ring

/-- **The cubic response of a squared entropy perturbation is four times the third central moment.**
For a real score $X$ on a finite probability space put $Y=(1+tX)^2$ and
$H(t)=E[Y\log Y]-E[Y]\log E[Y]$, using natural logs and $0\log0=0$. At $t=0$ its
second derivative is four times the variance of $X$. Its third derivative is four times
$E[(X-E[X])^3]$, including zero-mass atoms. The derivative identities also hold algebraically for
signed weights of sum one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.24(a), p. 320, which asks for the second-order entropy
expansion of a squared perturbation on the uniform cube. The third derivative for finite real
weights summing to one, even signed weights is proved here and equals four times the third
central moment; this does not assert a new log-Sobolev inequality. -/
theorem entropy_perturbation_skew {I : Type*} [Fintype I] (w x : I → ℝ)
    (mass : ∑ i, w i = 1) :
    let m := ∑ i,w i*x i
    let y := fun t i => (1+t*x i)^2
    let H := fun t => (∑ i,w i*(y t i*log (y t i))) - (∑ i,w i*y t i)*log (∑ i,w i*y t i)
    iteratedDeriv 2 H 0 = 4*∑ i,w i*(x i-m)^2 ∧ iteratedDeriv 3 H 0 = 4*∑ i,w i*(x i-m)^3 := by
  intro m y H
  let e := ∑ i,w i*x i^2
  have base i t : y t i = 1+(2*x i)*t+x i^2*t^2 := by dsimp [y]; ring
  have mean t : (∑ i,w i*y t i) = 1+(2*m)*t+e*t^2 := by
    have lin i : w i*y t i = w i+(w i*x i)*(2*t)+(w i*x i^2)*t^2 := by dsimp [y]; ring
    simp_rw [lin,sum_add_distrib,←sum_mul,mass]; dsimp [m,e]; ring
  have eq : H = fun t => (∑ i,w i * atom (2*x i) (x i^2) t) - atom (2*m) e t := by
    funext t; dsimp only [H]; simp_rw [mean,base,atom]
  have cd (b c : ℝ) (k : ℕ) : ContDiffAt ℝ k (atom b c) 0 := by
    unfold atom; fun_prop (disch := norm_num)
  have derivs (k : ℕ) : iteratedDeriv k H 0 =
      (∑ i,w i*iteratedDeriv k (atom (2*x i) (x i^2)) 0) - iteratedDeriv k (atom (2*m) e) 0 := by
    have each i : ContDiffAt ℝ k (fun t => w i * atom (2*x i) (x i^2) t) 0 :=
      contDiffAt_const.mul (cd _ _ _)
    rw [eq, iteratedDeriv_fun_sub (.sum fun i _ => each i) (cd _ _ _),
      iteratedDeriv_fun_sum (fun i _ => each i)]; simp_rw [iteratedDeriv_const_mul_field]
  have re2 i : w i*(x i-m)^2 = w i*x i^2 - (w i*x i)*(2*m)+w i*m^2 := by ring
  have re3 i : w i*(x i-m)^3 = w i*x i^3-(w i*x i^2)*(3*m)+(w i*x i)*(3*m^2)-w i*m^3 := by ring
  constructor
  · rw [derivs]; simp_rw [(jet _ _).1,re2,sum_add_distrib,sum_sub_distrib,←sum_mul,mass]
    have lin i : w i*(2*x i^2+(2*x i)^2) = 6*(w i*x i^2) := by ring
    simp_rw [lin,←mul_sum]; dsimp only [m,e]; ring
  · rw [derivs]
    simp_rw [(jet _ _).2,re3,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←sum_mul,mass]
    have lin i : w i*(6*x i^2*(2*x i)-(2*x i)^3) = 4*(w i*x i^3) := by ring
    simp_rw [lin,←mul_sum]; dsimp only [m,e]; ring

end MathlibExt.Probability
