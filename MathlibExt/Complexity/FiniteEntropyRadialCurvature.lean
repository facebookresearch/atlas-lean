/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset Real Filter
open scoped Topology

private noncomputable def phiLine (a b t : ℝ) := (a+t*b)*log (a+t*b)

private lemma second (a b : ℝ) (ha : 0 < a) : iteratedDeriv 2 (phiLine a b) 0 = b^2/a := by
  let g := fun t : ℝ => a+t*b
  have dg t : HasDerivAt g b t := by simpa [g] using (((hasDerivAt_id t).mul_const b).const_add a)
  have near : ∀ᶠ t in 𝓝 0, g t ≠ 0 := (dg 0).continuousAt.eventually_ne (by simpa [g] using ha.ne')
  have first : deriv (phiLine a b) =ᶠ[𝓝 0] fun t => b*(1+log (g t)) := by
    filter_upwards [near] with t h
    have d := ((dg t).mul ((dg t).log h)).deriv
    change deriv (fun t => g t * log (g t)) t = _
    convert d using 1; field_simp; ring
  rw [show (2:ℕ)=1+1 by decide, iteratedDeriv_succ,iteratedDeriv_one,first.deriv_eq]
  have d := ((((dg 0).log (by simpa [g] using ha.ne')).const_add 1).const_mul b).deriv
  convert d using 1; dsimp [g]; ring

/-- **Finite entropy curvature vanishes exactly in the radial directions.**
Let $I$ be a nonempty finite set with strictly positive weights $p_i$ (of any total mass),
strictly positive $x_i$ and arbitrary real $v_i$. Write $A=\sum p_i x_i$, $B=\sum p_i v_i$,
$\phi(s)=s\ln s$ and $H(t)=\sum_i p_i\phi(x_i+tv_i)-\phi(A+tB)$. Then the second derivative
$H''(0)$ equals $\sum p_i v_i^2/x_i-B^2/A$; it also equals the sum of $p_i x_i(v_i/x_i-B/A)^2$;
and it is zero exactly when $v=cx$ for some real $c$. When the weights sum to one, $H(t)$ is the
normalized entropy of the score $x+tv$ on the probability space with masses $p_i$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.49 in Exercise 10.22(b), p. 320, defines normalized
entropy for nonnegative scores on a probability space and asks about its equality and
homogeneity. The directional second derivative at an arbitrary strictly positive finite score
(allowing positive weights of any total mass) and its full nullspace are proved here, not
attributed to the exercise. -/
theorem finite_entropy_radial_curvature {I : Type*} [Fintype I] [Nonempty I]
    (p x v : I → ℝ) (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 < x i) :
    let A := ∑ i,p i*x i; let B := ∑ i,p i*v i
    let H := fun t : ℝ => (∑ i,p i*((x i+t*v i)*log (x i+t*v i))) - (A+t*B)*log (A+t*B)
    let D := iteratedDeriv 2 H 0
    D = (∑ i,p i*v i^2/x i)-B^2/A ∧ D = ∑ i,p i*x i*(v i/x i-B/A)^2 ∧
      (D=0 ↔ ∃ c : ℝ, ∀ i,v i=c*x i) := by
  classical
  intro A B H D
  have ap : 0 < A := sum_pos (fun i _ => mul_pos (hp i) (hx i)) univ_nonempty
  have cd a b (pos : 0<a) : ContDiffAt ℝ 2 (phiLine a b) 0 := by
    unfold phiLine; fun_prop (disch := simpa using pos.ne')
  have each i : ContDiffAt ℝ 2 (fun t => p i*phiLine (x i) (v i) t) 0 :=
    contDiffAt_const.mul (cd _ _ (hx i))
  have formula : D = (∑ i,p i*v i^2/x i)-B^2/A := by
    change iteratedDeriv 2 (fun t => (∑ i,p i*phiLine (x i) (v i) t) - phiLine A B t) 0 = _
    rw [iteratedDeriv_fun_sub (.sum fun i _ => each i) (cd A B ap),
      iteratedDeriv_fun_sum (fun i _ => each i)]
    simp_rw [iteratedDeriv_const_mul_field,second _ _ (hx _),second A B ap,mul_div_assoc]
  have scatter : D = ∑ i,p i*x i*(v i/x i-B/A)^2 := by
    have e i : p i*x i*(v i/x i-B/A)^2 = p i*v i^2/x i - (p i*v i)*(2*B/A) + (p i*x i)*(B/A)^2 := by
      field_simp [(hx i).ne',ap.ne']; ring
    rw [formula]; simp_rw [e,sum_add_distrib,sum_sub_distrib,←sum_mul]
    change _ = _ - B*(2*B/A)+A*(B/A)^2; field_simp; ring
  refine ⟨formula,scatter,?_⟩
  rw [scatter,sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (mul_pos (hp i) (hx i)).le (sq_nonneg _)]
  constructor
  · intro h; refine ⟨B/A,fun i => ?_⟩
    have e := (mul_eq_zero.mp (h i (mem_univ _))).resolve_left (mul_pos (hp i) (hx i)).ne'
    exact (div_eq_iff (hx i).ne').mp (sub_eq_zero.mp (sq_eq_zero_iff.mp e))
  · rintro ⟨c,h⟩ i _; have mean : B=c*A := by dsimp [A,B]; simp_rw [h,mul_left_comm (p _),←mul_sum]
    rw [h i,mean]; field_simp [(hx i).ne',ap.ne']; ring

end MathlibExt.Probability
